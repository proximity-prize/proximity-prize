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
  rcases cost with ⟨q3,q8,f7,g7⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,un,ut,ue,erz,q3,q8,g7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,hmin,ezr,erz,q3,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,q3,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,q3,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,ut,uk,hmin,ez,kz,kwz,q3,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f7⟩|⟨q3,q8,f7⟩|⟨q3,q8⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,uk,hmin,hg,q8,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,q3,q8,q2]
  ·rcases hf with q2|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,q3,q8,q2]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases splitMultiple53 hwke (by decide) (172) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,q3,q8,q2,q0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with q5|q5
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,q0,q5]
      ·rcases step53 k (122) with q7|q7
       ·rcases step53 i (0) with q9|q9
        ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,q3,q2,q5,q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,q5,q9]
       ·rcases splitMultiple53 h.hd (by decide) (17) with q9|q9
        ·rcases h.vCases with j2|⟨j2,g2,g0,g8,g1,y0⟩
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,q3,q8,q2,q7,q9,j2]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,q3,q8,q2,q5,j2,g2,y0]
        ·rcases step53 k (129) with j2|j2
         ·rcases step53 i (0) with j5|j5
          ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,q3,q2,q9,j2,j5]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,q9,j5]
         ·rcases splitMultiple53 h.hd (by decide) (18) with j5|j5
          ·rcases h.vCases with j7|⟨j7,o1,o7,o8,o9,o2⟩
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,q3,q8,q2,j2,j5,j7]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,q3,q8,q2,q9,j7,o1,o2]
          ·rcases splitGap53 h.q.hp (by decide) (166) with j7|j7
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,j5,j7]
           ·rcases splitMultiple53 h.hd (by decide) (19) with j9|j9
            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,j7,j9]
            ·rcases splitMultiple53 hwke (by decide) (215) with d10x0|d10x0
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,j9,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (20) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,d10x0,d11x0]
              ·rcases splitGap53 h.q.hp (by decide) (184) with d12x0|d12x0
               ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (21) with d13x0|d13x0
                ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,d12x0,d13x0]
                ·rcases step53 k (158) with d14x0|d14x0
                 ·rcases step53 i (0) with d15x0|d15x0
                  ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,q3,q2,d13x0,d14x0,d15x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d13x0,d15x0]
                 ·rcases splitMultiple53 h.hd (by decide) (22) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q3,q8,q2,d14x0,d15x0]
                  ·rcases step53 k (165) with d16x0|d16x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (23) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,q3,q8,q2,d16x0,d17x0,d18x0]
                     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,q3,q8,q2,d15x0,d18x0,d18x1,d18x5]
                    ·rcases splitGap53 h.q.hp (by decide) (210) with d18x0|d18x0
                     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (24) with d19x0|d19x0
                      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,d18x0,d19x0]
                      ·rcases splitMultiple53 hwke (by decide) (269) with d20x0|d20x0
                       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (25) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,d20x0,d21x0]
                        ·rcases splitGap53 h.q.hp (by decide) (228) with d22x0|d22x0
                         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (26) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,d22x0,d23x0]
                          ·rcases step53 k (194) with d24x0|d24x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d23x0,d24x0]
                           ·rcases splitMultiple53 h.hd (by decide) (27) with d25x0|d25x0
                            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q3,q8,q2,d24x0,d25x0]
                            ·rcases step53 k (201) with d26x0|d26x0
                             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (28) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q3,q8,q2,d26x0,d27x0]
                              ·rcases splitGap53 h.q.hp (by decide) (254) with d28x0|d28x0
                               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,d27x0,d28x0]
                               ·rcases splitMultiple53 h.hd (by decide) (29) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,d28x0,d29x0]
                                ·rcases splitMultiple53 hwke (by decide) (323) with d30x0|d30x0
                                 ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q2,d29x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (30) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,d30x0,d31x0]
                                  ·rcases splitGap53 h.q.hp (by decide) (272) with d32x0|d32x0
                                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d31x0,d32x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (31) with d33x0|d33x0
                                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,q3,q8,q2,d32x0,d33x0]
                                    ·rcases step53 k (230) with d34x0|d34x0
                                     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d33x0,d34x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (32) with d35x0|d35x0
                                      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q3,q8,q2,d34x0,d35x0]
                                      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,q3,q8,q2,d35x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hmin,q3,q8,q2,q1]
  ·rcases id hp with q2|⟨q2,j1⟩|q2
   ·linarith only[hmin,q3,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,q3,f7,j1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,f7,q2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,q3,f7]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,hmin,gr,her,hw,q3,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t9:=h.q.he.2;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have m1:=h.cz;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m4,m1,ut,av,hmin,hg,hk,lmu,wax0,wax1,q2]
    ·linarith only[w3,t9,w6,m3,m4,m1,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m4,m1,ut,av,hmin,hg,hk,wax0,wax1,wax3,q2]
    ·linarith only[w3,t9,w6,h.q.hv.2,m3,m4,m1,ut,uv,hmin,hg,hk,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m4,m1,ut,av,hmin,hg,hk,lmu,wax0,wax3,q2]
    ·linarith only[w3,t9,w6,m3,m4,m1,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,q2]
   ·linarith only[w3,w6,m3,m4,m1,un,ut,ue,hmin,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[t9,w6,w0,h.q.ha,m3,m4,m1,ut,av,cm,hmin,hk,hL,lmu,g0x0,y,q2]
   ·linarith only[t9,w6,m3,m4,m1,ut,uv,ue,cm,hmin,hk,rv,lmu,g0x0,y,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q2|⟨q2,j1,j8,f2,f6⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax1,j1,j8]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q2|⟨q2,j1,j8,f2,f6⟩
    ·rcases splitMultiple53 htri (by decide) (11) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,high.eq,wax0,q1]
     ·rcases step53 i (0) with q0|q0
      ·rcases splitMultiple53 hgap (by decide) (38) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,hg,ie,high.eq,wax0,wax2,q2,q5]
       ·rcases splitMultiple53 h.hd (by decide) (16) with q7|q7
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q0,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,q2,q0,q7]
      ·rcases splitMultiple53 h.hd (by decide) (16) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,g0x0,wax0,wax2,q2,q1,q0,q5]
       ·rcases splitMultiple53 hkpe (by decide) (44) with q7|q7
        ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q0,q5,q7]
        ·rcases splitMultiple53 h.hd (by decide) (17) with q9|q9
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,wax0,wax2,q2,q0,q7,q9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,hg,high.eq,wax0,wax2,q2,q0,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax2,j1,j8]
   ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1,j8,f2,f6⟩
    ·rcases h.vCases with q1|⟨q1,q6,j3,j6,f8,f9⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,hmin,lm,high.w5,g0x0,wax0,wax1,wax2,q2,q1,q0]
      ·rcases h.cash67 with q5|⟨q5,j4⟩
       ·linarith only[q2,q5]
       ·rcases splitMultiple53 hgre (by decide) (1) with q7|q7
        ·rcases step53 e (0) with q9|q9
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q0,q9]
         ·rcases h.uCases with j2|⟨j2,g2,g0,g8,g1⟩
          ·rcases step53 p (1682) with j5|j5
           ·rcases step53 w (341) with j7|j7
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,yn,ya,hmin,hg,high.eq,wax0,wax1,wax2,q1,j4,j2,j5,j7]
            ·rcases splitMultiple53 h.hd (by decide) (16) with j9|j9
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j2,j7,j9]
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,q7,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,q7,q9,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d14x0]
                  ·rcases step53 k (253) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q7,q9,j2,j5,d14x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j2,j5,d15x0,d16x0]
                    ·rcases splitMultiple53 hkpe (by decide) (67) with d17x0|d17x0
                     ·linarith only[high.eq,g0x0,wax0,q7,q9,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j4,j2,j5,d17x0,d18x0]
                      ·rcases splitMultiple53 hrp (by decide) (-57) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                        ·linarith only[high.eq,g0x0,wax0,q7,q9,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                         ·linarith only[h.q.he.2,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases step53 k (293) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q7,q9,j2,j5,d21x0,d22x0]
                          ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j2,j5,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                            ·linarith only[high.eq,g0x0,wax0,q7,q9,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j4,j2,j5,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (64) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q9,j2,j5,d25x0,d26x0]
                              ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                               ·linarith only[high.eq,g0x0,wax0,q7,q9,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                                ·linarith only[h.q.he.2,wax0,d26x0,d27x0,d28x0]
                                ·rcases step53 w (533) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,q1,j4,j2,j5,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (25) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j2,j5,d29x0,d30x0]
                                  ·rcases splitMultiple53 hkpe (by decide) (87) with d31x0|d31x0
                                   ·linarith only[high.eq,g0x0,wax0,q7,q9,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (26) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,j4,j2,j5,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (90) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,q7,q9,d32x0,d33x0]
                                     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q7,q9,j2,j5,d33x0]
                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q9,j2,j5,d18x0,d19x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q9,j2,j5,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j4,q9,j2,j5,j9,d10x0]
           ·rcases step53 w (341) with j7|j7
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hmin,hg,high.eq,wax0,wax1,wax2,q1,q0,j2,j7]
            ·rcases splitMultiple53 h.hd (by decide) (16) with j9|j9
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j2,j7,j9]
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,q7,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,q7,q9,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d14x0]
                  ·rcases step53 p (2002) with d15x0|d15x0
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q7,q9,j2,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j2,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,q7,q9,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j4,j2,d15x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,q7,q9,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,wax0,d20x0,d21x0,d22x0]
                          ·rcases step53 k (293) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q7,q9,j2,d15x0,d22x0,d23x0]
                           ·rcases splitMultiple53 h.hd (by decide) (22) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j2,d15x0,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (77) with d25x0|d25x0
                             ·linarith only[high.eq,g0x0,wax0,q7,q9,d24x0,d25x0]
                             ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j4,j2,d15x0,d25x0,d26x0]
                              ·rcases splitMultiple53 hgap (by decide) (64) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q9,j2,d15x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hkpe (by decide) (81) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,q7,q9,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                                 ·linarith only[h.q.he.2,wax0,d27x0,d28x0,d29x0]
                                 ·rcases step53 w (533) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,q1,j4,j2,d15x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j2,d15x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 hkpe (by decide) (87) with d32x0|d32x0
                                    ·linarith only[high.eq,g0x0,wax0,q7,q9,d31x0,d32x0]
                                    ·rcases splitMultiple53 h.hd (by decide) (26) with d33x0|d33x0
                                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,j4,j2,d15x0,d32x0,d33x0]
                                     ·rcases splitMultiple53 hkpe (by decide) (90) with d34x0|d34x0
                                      ·linarith only[high.eq,g0x0,wax0,q7,q9,d33x0,d34x0]
                                      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q7,q9,j2,d15x0,d34x0]
                        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q9,j2,d15x0,d19x0,d20x0]
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q7,q9,j2,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j2,d16x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,q7,q9,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,q0,j2,d18x0,d19x0]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,q7,q9,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,wax0,d20x0,d21x0,d22x0]
                          ·rcases step53 p (2322) with d23x0|d23x0
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q7,q9,j2,d22x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j2,d23x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·linarith only[high.eq,g0x0,wax0,q7,q9,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,j4,j2,d23x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q9,j2,d23x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·linarith only[high.eq,g0x0,wax0,q7,q9,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·linarith only[h.q.he.2,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,q1,j4,j2,d23x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,j2,d23x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,q7,q9,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,j4,j2,d23x0,d33x0,d34x0]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·linarith only[high.eq,g0x0,wax0,q7,q9,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j4,q7,q9,j2,d23x0,d35x0]
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q7,q9,j2,d22x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j2,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·linarith only[high.eq,g0x0,wax0,q7,q9,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,q0,j2,d26x0,d27x0]
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q9,j2,d27x0,d28x0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·linarith only[high.eq,g0x0,wax0,q7,q9,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·linarith only[h.q.he.2,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,q1,q0,j2,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,j2,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,q7,q9,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,q1,q0,j2,d33x0,d34x0]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·linarith only[high.eq,g0x0,wax0,q7,q9,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q7,q9,j2,d35x0]
                        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q9,j2,d19x0,d20x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q0,q9,j2,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax0,wax1,wax2,q1,q0,q9,j2,j9,d10x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,um,hmin,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,q0,q9,g0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q7]
     ·linarith only[q2,f8]
    ·rcases h.vCases with q1|⟨q1,q6,j3,j6,f8,f9⟩
     ·rcases step53 e (0) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,j1,q0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,q2,j8,q1,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q6,f9]
    ·rcases h.vCases with q1|⟨q1,q6,j3,j6,f8,f9⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with q0|q0
      ·rcases step53 p (828) with q5|q5
       ·rcases step53 k (213) with q7|q7
        ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,j1,q1,q7]
        ·rcases splitMultiple53 h.hd (by decide) (16) with q9|q9
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,f2,q1,q5,q7,q9]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,q2,j1,f2,q1,q5,q9]
       ·rcases step53 e (0) with q7|q7
        ·linarith only[h.q.hi,j1,q1,q7]
        ·rcases step53 w (341) with q9|q9
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,hg,high.eq,wax0,wax1,wax2,q2,q1,q9]
         ·rcases splitMultiple53 h.hd (by decide) (16) with j2|j2
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q9,j2]
          ·rcases splitMultiple53 hrp (by decide) (-46) with j5|j5
           ·rcases splitMultiple53 h.hd (by decide) (17) with j7|j7
            ·linarith only[high.eq,g0x0,q0,j5,j7]
            ·rcases splitMultiple53 hrp (by decide) (-49) with j9|j9
             ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
              ·linarith only[high.eq,g0x0,wax0,q0,q7,j9,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
               ·linarith only[h.q.he.2,high.eq,wax0,j9,d10x0,d11x0]
               ·rcases step53 k (253) with d12x0|d12x0
                ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j1,q1,d11x0,d12x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q1,d12x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (67) with d14x0|d14x0
                  ·linarith only[high.eq,g0x0,wax0,q0,q7,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,q2,q1,d14x0,d15x0]
                   ·rcases splitMultiple53 hrp (by decide) (-57) with d16x0|d16x0
                    ·rcases splitMultiple53 hkpe (by decide) (71) with d17x0|d17x0
                     ·linarith only[high.eq,g0x0,wax0,q0,q7,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                      ·linarith only[h.q.he.2,high.eq,wax0,d16x0,d17x0,d18x0]
                      ·rcases step53 k (293) with d19x0|d19x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j1,q1,d18x0,d19x0]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q1,d19x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (77) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,q0,q7,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,q2,q1,d21x0,d22x0]
                          ·rcases splitMultiple53 hgap (by decide) (64) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q7,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (81) with d24x0|d24x0
                            ·linarith only[high.eq,g0x0,wax0,q0,q7,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                             ·linarith only[h.q.he.2,wax0,d23x0,d24x0,d25x0]
                             ·rcases step53 w (533) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,q2,q1,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,d26x0,d27x0]
                               ·rcases splitMultiple53 hkpe (by decide) (87) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,q0,q7,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,q2,q1,d28x0,d29x0]
                                 ·rcases splitMultiple53 hkpe (by decide) (90) with d30x0|d30x0
                                  ·linarith only[high.eq,g0x0,wax0,q0,q7,d29x0,d30x0]
                                  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q0,q7,d30x0]
                    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q7,d15x0,d16x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q7,j7,j9]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,q2,q1,q7,j2,j5]
      ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,j1,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j8,q1,q6]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j1,j8]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j1,j8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1,j8,f2,f6⟩
     ·rcases h.vCases with q1|⟨q1,q6,j3,j6,f8,f9⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,av,hmin,lm,high.w5,g0x0,wax0,y7,q2,q1,q0]
       ·rcases h.cash67 with q5|⟨q5,j4⟩
        ·linarith only[q2,q5]
        ·rcases splitMultiple53 hgre (by decide) (1) with q7|q7
         ·rcases step53 e (0) with q9|q9
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q0,q9]
          ·rcases h.uCases with j2|⟨j2,g2,g0,g8,g1⟩
           ·rcases step53 w (341) with j5|j5
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hmin,hg,high.eq,wax0,y7,q1,q0,j2,j5]
            ·rcases splitMultiple53 h.hd (by decide) (16) with j7|j7
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j2,j5,j7]
             ·rcases splitMultiple53 hkpe (by decide) (74) with j9|j9
              ·linarith only[high.eq,g0x0,wax0,q7,q9,j7,j9]
              ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
               ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,y7,q1,q0,j2,j9,d10x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d11x0|d11x0
                ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
                 ·linarith only[high.eq,g0x0,q7,d11x0,d12x0]
                 ·rcases step53 w (405) with d13x0|d13x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,y7,q1,q0,j2,d12x0,d13x0]
                  ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j2,d13x0,d14x0]
                   ·rcases splitMultiple53 hrp (by decide) (-54) with d15x0|d15x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                     ·linarith only[high.eq,g0x0,q7,d15x0,d16x0]
                     ·rcases splitMultiple53 hkpe (by decide) (91) with d17x0|d17x0
                      ·linarith only[high.eq,g0x0,wax0,q7,q9,d16x0,d17x0]
                      ·rcases splitMultiple53 hgap (by decide) (56) with d18x0|d18x0
                       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,j2,d17x0,d18x0]
                       ·rcases splitMultiple53 h.hd (by decide) (21) with d19x0|d19x0
                        ·linarith only[high.eq,g0x0,q7,d18x0,d19x0]
                        ·rcases step53 k (381) with d20x0|d20x0
                         ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q7,q9,j2,d19x0,d20x0]
                         ·rcases splitMultiple53 h.hd (by decide) (22) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,eq7,y7,q1,q0,j2,d20x0,d21x0]
                          ·rcases splitMultiple53 hkpe (by decide) (100) with d22x0|d22x0
                           ·linarith only[high.eq,g0x0,wax0,q7,q9,d21x0,d22x0]
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d23x0|d23x0
                            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,y7,q1,q0,j2,d22x0,d23x0]
                            ·rcases splitMultiple53 hgap (by decide) (64) with d24x0|d24x0
                             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q9,j2,d23x0,d24x0]
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                              ·linarith only[high.eq,g0x0,q7,d24x0,d25x0]
                              ·rcases step53 k (433) with d26x0|d26x0
                               ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q7,q9,j2,d25x0,d26x0]
                               ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,eq7,y7,q1,q0,j2,d26x0,d27x0]
                                ·rcases splitMultiple53 hkpe (by decide) (113) with d28x0|d28x0
                                 ·linarith only[high.eq,g0x0,wax0,q7,q9,d27x0,d28x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,y7,q1,q0,j2,d28x0,d29x0]
                                  ·rcases splitMultiple53 hgap (by decide) (72) with d30x0|d30x0
                                   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q9,j2,d29x0,d30x0]
                                   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q7,q9,j2,d30x0]
                    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax0,y7,q1,q0,q9,j2,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q1,q0,q9,j2,d10x0,d11x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,um,hmin,high.eq,high.w5,g0x0,wax0,y7,q1,q0,q9,g0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,high.eq,high.w2,g0x0,wax0,y7,q0,q7]
      ·linarith only[q2,f8]
     ·rcases h.vCases with q1|⟨q1,q6,j3,j6,f8,f9⟩
      ·rcases step53 e (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,q2,j1,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,y7,q2,j8,q1,q0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,wax0,y7,q1,q6,f9]
     ·rcases h.vCases with q1|⟨q1,q6,j3,j6,f8,f9⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with q0|q0
       ·rcases step53 p (2108) with q5|q5
        ·rcases step53 k (277) with q7|q7
         ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,j1,q1,q7]
         ·rcases splitMultiple53 h.hd (by decide) (16) with q9|q9
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,f2,q1,q5,q7,q9]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,y7,q2,j1,f2,q1,q5,q9]
        ·rcases step53 e (0) with q7|q7
         ·linarith only[h.q.hi,j1,q1,q7]
         ·rcases step53 k (277) with q9|q9
          ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,j1,q1,q9]
          ·rcases splitMultiple53 h.hd (by decide) (16) with j2|j2
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,q1,q9,j2]
           ·rcases splitMultiple53 hkpe (by decide) (74) with j5|j5
            ·linarith only[high.eq,g0x0,wax0,q0,q7,j2,j5]
            ·rcases splitMultiple53 h.hd (by decide) (17) with j7|j7
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,y7,q2,q1,j5,j7]
             ·rcases splitMultiple53 hrp (by decide) (-49) with j9|j9
              ·rcases splitMultiple53 h.hd (by decide) (18) with d10x0|d10x0
               ·linarith only[high.eq,g0x0,q0,j9,d10x0]
               ·rcases step53 w (405) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,y7,q2,q1,d10x0,d11x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d12x0|d12x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,d11x0,d12x0]
                 ·rcases splitMultiple53 hrp (by decide) (-54) with d13x0|d13x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d14x0|d14x0
                   ·linarith only[high.eq,g0x0,q0,d13x0,d14x0]
                   ·rcases splitMultiple53 hkpe (by decide) (91) with d15x0|d15x0
                    ·linarith only[high.eq,g0x0,wax0,q0,q7,d14x0,d15x0]
                    ·rcases splitMultiple53 hgap (by decide) (56) with d16x0|d16x0
                     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q7,d14x0,d16x0]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                      ·linarith only[high.eq,g0x0,q0,d16x0,d17x0]
                      ·rcases step53 k (381) with d18x0|d18x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j1,q1,d17x0,d18x0]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,q1,d18x0,d19x0]
                        ·rcases splitMultiple53 hkpe (by decide) (100) with d20x0|d20x0
                         ·linarith only[high.eq,g0x0,wax0,q0,q7,d19x0,d20x0]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,q2,q1,d20x0,d21x0]
                          ·rcases splitMultiple53 hgap (by decide) (64) with d22x0|d22x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q7,d21x0,d22x0]
                           ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                            ·linarith only[high.eq,g0x0,q0,d22x0,d23x0]
                            ·rcases step53 k (433) with d24x0|d24x0
                             ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j1,q1,d23x0,d24x0]
                             ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,q1,d24x0,d25x0]
                              ·rcases splitMultiple53 hkpe (by decide) (113) with d26x0|d26x0
                               ·linarith only[high.eq,g0x0,wax0,q0,q7,d25x0,d26x0]
                               ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,q2,q1,d26x0,d27x0]
                                ·rcases splitMultiple53 hgap (by decide) (72) with d28x0|d28x0
                                 ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q7,d27x0,d28x0]
                                 ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q0,q7,d28x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,y7,q2,q1,q7,d12x0,d13x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q1,q7,j7,j9]
       ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,j1,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j8,q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,q2,j1,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,q2,j1,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,j1⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,la,high.eq,g0x0,g0x1,y,q2,j1]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6,f8⟩|⟨q1,q6,j3,j6,f8⟩
    ·rcases h.vCases with q0|⟨q0,q4,j0,f1,f5,g3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,g0x1,y,q2,q1,q0,q5]
      ·rcases h.cash67 with q7|⟨q7,f4⟩
       ·linarith only[q1,q7]
       ·rcases step53 r (341) with q9|q9
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,av,hmin,lm,high.w2,g0x0,g0x1,y,q2,q5,q9]
        ·rcases splitMultiple53 h.hd (by decide) (16) with j2|j2
         ·rcases h.uCases with j5|⟨j5,g9,g5,y1,y3⟩
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,q9,j2,j5]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,um,hmin,lm,high.eq,high.w5,g0x0,g0x1,y,q2,q0,q5,g5]
         ·rcases splitMultiple53 hgre (by decide) (1) with j5|j5
          ·rcases step53 e (0) with j7|j7
           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q5,j2,j7]
           ·rcases h.uCases with j9|⟨j9,t0,o3,t1,t2⟩
            ·rcases step53 k (385) with d10x0|d10x0
             ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j2,j5,j7,j9,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,q5,j5,j7,j9,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j7,j9,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
                ·linarith only[high.eq,g0x0,j5,d12x0,d13x0]
                ·rcases splitMultiple53 hgap (by decide) (101) with d14x0|d14x0
                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,g0x1,y,q2,q0,q5,j7,j9,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                  ·linarith only[high.eq,g0x0,j5,d14x0,d15x0]
                  ·rcases step53 p (1042) with d16x0|d16x0
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j5,j7,j9,d15x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,f4,j5,j7,j9,d16x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,q2,j5,j7,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j9,d16x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j7,j9,d16x0,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,j5,d21x0,d22x0]
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j5,j7,j9,d16x0,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,f4,j5,j7,j9,d16x0,d23x0,d24x0]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,q2,j5,j7,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j9,d16x0,d25x0,d26x0]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·linarith only[high.eq,g0x0,j5,d27x0,d28x0]
                               ·rcases step53 k (589) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j5,j7,j9,d16x0,d28x0,d29x0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,f4,j5,j7,j9,d16x0,d29x0,d30x0]
                                 ·rcases splitMultiple53 hrp (by decide) (-145) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (27) with d32x0|d32x0
                                   ·linarith only[high.eq,g0x0,j5,d31x0,d32x0]
                                   ·rcases splitMultiple53 hrp (by decide) (-150) with d33x0|d33x0
                                    ·rcases splitMultiple53 h.hd (by decide) (28) with d34x0|d34x0
                                     ·linarith only[high.eq,g0x0,j5,d33x0,d34x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j5,j7,j9,d16x0,d34x0]
                                    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j7,j9,d16x0,d32x0,d33x0]
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j7,j9,d16x0,d30x0,d31x0]
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j7,j9,d16x0,d26x0,d27x0]
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j5,j7,j9,d15x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,q5,j5,j7,j9,d17x0,d18x0]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,q2,j5,j7,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j9,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,g0x1,y,q2,q0,q5,j7,j9,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,j5,d21x0,d22x0]
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j5,j7,j9,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,q5,j5,j7,j9,d23x0,d24x0]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,q2,j5,j7,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j9,d25x0,d26x0]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·linarith only[high.eq,g0x0,j5,d27x0,d28x0]
                               ·rcases step53 p (1362) with d29x0|d29x0
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j5,j7,j9,d28x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,f4,j5,j7,j9,d29x0,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·linarith only[high.eq,g0x0,j5,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·linarith only[high.eq,g0x0,j5,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j5,j7,j9,d29x0,d35x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j7,j9,d29x0,d33x0,d34x0]
                                   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,f4,j7,j9,d29x0,d31x0,d32x0]
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j5,j7,j9,d28x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q0,q5,j5,j7,j9,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·linarith only[high.eq,g0x0,j5,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·linarith only[high.eq,g0x0,j5,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j5,j7,j9,d35x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,high.w5,g0x0,g0x1,y,q2,q0,q5,j7,j9,d33x0,d34x0]
                                   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j7,j9,d31x0,d32x0]
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,high.w5,g0x0,g0x1,y,q2,q0,q5,j7,j9,d26x0,d27x0]
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,um,high.eq,high.w5,g0x0,g0x1,y,q2,q0,q5,j2,j7,o3]
          ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,g0x1,y,q2,q0,q5,j2,j5]
     ·linarith only[q1,f5]
    ·rcases h.vCases with q0|⟨q0,q4,j0,f1,f5,g3⟩
     ·rcases splitMultiple53 hrp (by decide) (-86) with q5|q5
      ·rcases splitMultiple53 hkpe (by decide) (91) with q7|q7
       ·linarith only[h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q2,q1,j3,q5,q7]
       ·rcases splitMultiple53 hrp (by decide) (-87) with q9|q9
        ·rcases splitMultiple53 hkpe (by decide) (92) with j2|j2
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q2,q6,q9,j2]
         ·rcases splitMultiple53 hrp (by decide) (-88) with j5|j5
          ·rcases splitMultiple53 h.hd (by decide) (16) with j7|j7
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,j5,j7]
           ·rcases step53 e (0) with j9|j9
            ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q2,q1,q6,j7,j9]
            ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,j3,q0,j7,j9]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,q6,j3,q0,j2,j5]
        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,q6,j3,q0,q7,q9]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,q2,q1,q6,j3,q0,q5]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q4,g3]
    ·rcases h.vCases with q0|⟨q0,q4,j0,f1,f5,g3⟩
     ·rcases step53 r (341) with q5|q5
      ·linarith only[h.q.he.2,h.q.ha,hmin,lm,g0x0,q6,q0,q5]
      ·rcases splitMultiple53 h.hd (by decide) (16) with q7|q7
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,q5,q7]
       ·rcases splitMultiple53 hgre (by decide) (1) with q9|q9
        ·rcases step53 p (428) with j2|j2
         ·rcases step53 k (385) with j5|j5
          ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q6,q0,q7,j5]
          ·rcases splitMultiple53 h.hd (by decide) (17) with j7|j7
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,j6,q0,j2,j5,j7]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,j6,q0,j2,j7]
         ·rcases step53 e (0) with j5|j5
          ·linarith only[h.q.hi,q6,q0,j5]
          ·rcases step53 k (385) with j7|j7
           ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q6,q0,q7,j7]
           ·rcases splitMultiple53 h.hd (by decide) (17) with j9|j9
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,q9,j5,j7,j9]
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j5,j9,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
              ·linarith only[high.eq,g0x0,q9,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (101) with d12x0|d12x0
               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,high.w5,g0x0,g0x1,y,q2,q1,q0,j5,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                ·linarith only[high.eq,g0x0,q9,d12x0,d13x0]
                ·rcases step53 k (453) with d14x0|d14x0
                 ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q6,q0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,q9,j5,d14x0,d15x0]
                  ·rcases splitMultiple53 hkpe (by decide) (119) with d16x0|d16x0
                   ·linarith only[high.eq,g0x0,q2,q9,j5,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,d16x0,d17x0]
                    ·rcases splitMultiple53 hgap (by decide) (117) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,high.w5,g0x0,g0x1,y,q2,q1,q0,j5,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,q9,d18x0,d19x0]
                      ·rcases step53 k (521) with d20x0|d20x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q6,q0,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,q9,j5,d20x0,d21x0]
                        ·rcases splitMultiple53 hkpe (by decide) (136) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,q2,q9,j5,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,d22x0,d23x0]
                          ·rcases splitMultiple53 hrp (by decide) (-134) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,q9,d24x0,d25x0]
                            ·rcases step53 k (589) with d26x0|d26x0
                             ·linarith only[h.q.he.2,lm,high.eq,g0x0,q2,q6,q0,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,q9,j5,d26x0,d27x0]
                              ·rcases splitMultiple53 hrp (by decide) (-145) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                                ·linarith only[high.eq,g0x0,q9,d28x0,d29x0]
                                ·rcases splitMultiple53 hrp (by decide) (-150) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with d31x0|d31x0
                                  ·linarith only[high.eq,g0x0,q9,d30x0,d31x0]
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,q9,j5,d31x0]
                                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,g0x1,y,q2,q1,q0,j5,d29x0,d30x0]
                               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,q2,q1,q0,j5,d27x0,d28x0]
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,g0x1,y,q2,q1,q0,j5,d23x0,d24x0]
        ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q6,q9]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,q2,q1,q6,j3]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,q2,q1,q6,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,j1,j8⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,cm,hmin,la,high.eq,g0x0,y,q2]
   ·rcases h.vCases with q1|⟨q1,q6,j3,j6,f8,f9⟩
    ·rcases h.uCases with q0|⟨q0,q4,j0,f1,f5⟩
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,cm,hmin,lm,la,high.eq,g0x0,y,q2,j1,q1,q0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,cm,hmin,high.eq,g0x0,y,q2,j1,q4,j0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,y,q2,j1,q1,q6,f9]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f7,g7⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·linarith only[h.q.hc,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ue,ezr,kwz,q3,q8,f7,g7]
  ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
   ·linarith only[h.pay.pos,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[h.pay.pos,q2,q1]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,hmin,ezr,erz,q3,q8,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[h.pay.pos,q1,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,hmin,ezr,erz,az,q3,q8,q2,q4]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ez,ezr,q3,q8,q2,q6]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,erz,q3,q8,q2,q1,j6]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[h.pay.pos,q1,q0]
     ·linarith only[h.pay.pos,q6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,q3,q8,q1,j6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,q3,q8,j6,q4]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hmin,hz.hw,q3,q8,q1,j6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,q3,q8,q1,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,q3,q8,q1,q0]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,ez,erz,q3,q8,q1,j3,j6]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[h.pay.pos,q1,q0]
     ·linarith only[h.pay.pos,q6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,hz.hw,q3,q8,q1,j6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,q3,q8,q1,q0,q4]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,hz.hw,q3,q8,q1,j6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,q3,q8,q1,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,q3,q8,q1,q0]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q4⟩|q0|q0|q0
     ·linarith only[h.pay.pos,q1,q0]
     ·linarith only[h.pay.pos,q6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,hz.hw,q3,q8,q1,j6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,q3,q8,q1,q0,q4]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hmin,hz.hw,q3,q8,q1,j6,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,q3,q8,q1,q0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,q3,q8,q1,q0]
  ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
   ·linarith only[h.pay.pos,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[h.pay.pos,q2,q1]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,hmin,ezr,erz,q3,q8,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,hmin,ezr,erz,az,q3,q8,q2,q6]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ez,ezr,q3,q8,q2,q6]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,erz,q3,q8,q2,q1,j6]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,q3,q8,q2,q1,j6]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,ez,erz,q3,q8,q1,j3,j6]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,q3,q8,q2,q1,j6]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,q3,q8,q2,q1,j6]
  ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
   ·linarith only[h.pay.pos,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[h.pay.pos,q2,q1]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,hmin,ezr,erz,q3,q8,q6]
   ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,av,hmin,ezr,erz,az,q3,q8,q2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,hmin,ez,kwz,q3,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f7⟩|⟨q3,q8,f7⟩|⟨q3,q8⟩
  ·rcases hf with q2|q2
   ·by_cases tt:0<T
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hi,h.q.ha,h.q.hK,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,h.pay.pole.1,un,um,ut,av,uk,hmin,hg,ie,hw,lf,q3,q8,q2,h.pay.fixed67 tt]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hi,h.q.ha,h.q.hK,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,h.pay.pole.1,un,um,ut,av,uk,hmin,hg,ie,hw,lf,q3,q8,q2,le_of_not_gt tt]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,q3,q8,q2]
  ·rcases hf with q2|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,q3,q8,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,q3,q8,q2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,gr,her,q3,f7]
  ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,gr,her,hw,q3,f7]
  ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,gr,her,hw,q3,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have m1:=h.cz;have m2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[w3,t9,w0,w1,h.q.ha,m2,h.so,m1,t7,t4,av,hmin,hg,hk,hX,lmu,wax0,wax1,q2]
    ·linarith only[w3,t9,w1,m2,h.so,m1,t7,um,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[w3,t9,w0,w1,h.q.ha,m2,h.so,m1,t7,t4,av,hmin,hg,hk,xmu,wax0,wax1,wax3,q2]
    ·linarith only[w3,t9,w1,m2,h.so,m1,t7,um,ut,uv,hmin,hg,hk,xmu,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[w3,t9,w0,w1,h.q.ha,m2,h.so,m1,t7,t4,av,hmin,hg,hk,lmu,wax0,wax2,wax3,q2]
    ·linarith only[w3,t9,w1,m2,h.so,m1,t7,um,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q2]
   ·rcases h.vCases with q2|⟨q2,j1,j8,f2,f6,o4⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[w3,h.q.hr,h.q.hs,m2,m1,t7,re,ut,ue,hmin,hk,g0x0,wax0,wax1,wax2,q2,q1]
     ·rcases h.uCases with q0|⟨q0,q4,j0,f1,f5⟩
      ·linarith only[w3,h.q.hr,h.q.hs,m2,m1,t7,re,ue,hmin,hk,g0x0,wax0,wax1,wax2,q2,q1,q0]
      ·rcases splitGap53 h.modT (by decide) (1) with q5|q5
       ·rcases step53 r (1) with q7|q7
        ·linarith only[t7,w3,t9,w1,m2,m1,um,hmin,hk,g0x0,wax0,wax1,wax2,q2,q6,j0,f5,q5,q7]
        ·linarith only[w3,t9,w1,m2,m1,t7,uk,hmin,hk,g0x0,wax0,wax1,wax2,q2,q6,q0,j0,q7]
       ·linarith only[w3,w1,m2,m1,t7,uk,ur,ue,hmin,hk,g0x0,wax0,wax1,wax2,q2,q0,q5]
    ·have vr:=hv q2
     linarith only[w3,t9,h.q.hi,m2,m1,t7,t4,hmin,hk,hs,g0x0,wax0,wax1,wax2,q2,o4,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[t9,w0,w1,h.q.ha,m2,h.so,m1,t7,t4,av,cm,hmin,hk,hX,lmu,xmu,g0x0,y,q2]
   ·linarith only[t9,w1,m2,m1,t7,ut,uv,uk,ur,ue,cm,hmin,hk,lmu,xmu,g0x0,y,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.pay.pos,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.pay.pos,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hgre (by decide) (-101) with q2|q2
    ·rcases splitMultiple53 hkpe (by decide) (334) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,q2,q1]
     ·rcases splitMultiple53 hgap (by decide) (309) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,q1,q0]
      ·rcases splitMultiple53 hkpe (by decide) (335) with q5|q5
       ·linarith only[h.pay.pos,h.q.hv.1,h.q.ha,h.b0,h.so,ie,q2,q0,q5]
       ·rcases splitMultiple53 hgre (by decide) (-102) with q7|q7
        ·rcases splitMultiple53 hwke (by decide) (2023) with q9|q9
         ·rcases h.uCases with j2|⟨j2,g2,g0,g8,g1⟩
          ·rcases h.vCases with j5|⟨j5,g9,g5,y1,y3,t3⟩
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q7,q9,j2,j5]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q0,j2,j5,g9]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q0,g2,g0]
         ·rcases step53 G (2076) with j2|j2
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,q9,j2]
          ·rcases splitMultiple53 hwke (by decide) (2024) with j5|j5
           ·linarith only[h.pay.pos,high.eq,g0x0,wax0,q7,j2,j5]
           ·rcases splitGap53 h.q.hp (by decide) (726) with j7|j7
            ·linarith only[h.pay.pos,hg,high.eq,wax0,q7,j5,j7]
            ·rcases splitMultiple53 hgap (by decide) (312) with j9|j9
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,j7,j9]
             ·rcases splitMultiple53 hgre (by decide) (-103) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d10x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,j9,d10x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,q5,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,wax2,q2]
   ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1,j8,f2,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[h.pay.pos,q2,q1]
     ·rcases splitGap53 h.modT (by decide) (686) with q0|q0
      ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q0]
      ·rcases splitMultiple53 h4 (by decide) (768) with q5|q5
       ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q5]
       ·rcases splitMultiple53 hgap (by decide) (342) with q7|q7
        ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q5,q7]
        ·rcases splitMultiple53 hwke (by decide) (2224) with q9|q9
         ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,q7,q9]
         ·rcases splitMultiple53 hkpe (by decide) (428) with j2|j2
          ·linarith only[h.pay.pos,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,q7,q9,j2]
          ·rcases splitMultiple53 hgap (by decide) (343) with j5|j5
           ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q6,j2,j5]
           ·rcases splitMultiple53 hkpe (by decide) (429) with j7|j7
            ·linarith only[h.pay.pos,h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,j5,j7]
            ·rcases splitMultiple53 hgap (by decide) (344) with j9|j9
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q6,j7,j9,d10x0]
              ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,wax2,q6,j5,d10x2]
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,j9,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·linarith only[h.pay.pos,high.eq,g0x0,wax0,j9,d10x0,d11x0]
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·linarith only[h.pay.pos,h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q6,d11x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·linarith only[h.pay.pos,h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d13x0,d14x0]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d15x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·linarith only[h.pay.pos,g0x0,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,d17x0,d18x0]
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·linarith only[h.pay.pos,h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d19x0,d20x0]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·linarith only[h.pay.pos,h.q.he.2,hg,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q6,d21x0,d22x0]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d18x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q6,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·linarith only[h.pay.pos,h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q6,d25x0,d26x0]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·linarith only[h.pay.pos,high.eq,g0x0,wax0,d26x0,d27x0,d28x0]
                                ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,d28x0]
                   ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,q6,d14x0,d15x0]
    ·rcases step53 p (6773) with q1|q1
     ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,q2,j1,j8,f2,q1]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q0|q0
      ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q1,q0]
      ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,j8,f2,q0]
    ·rcases h.vCases with q1|⟨q1,q6,j3,j6,f8,f9⟩
     ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q2,j1,f2,q1]
     ·linarith only[h.pay.pos,h.q.he.2,h.q.hi,high.w2,j8,q1,q6]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j1,f2]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j1,f2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1,j8,f2,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[h.pay.pos,q2,q1]
      ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,q6]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,q2,j8,f2]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w5,g0x0,wax0,y7,q2,j1,f2]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,q2,j1,f2]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,q2,j1,f2]
    ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1,j8,f2,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[h.pay.pos,q2,q1]
      ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8,q6]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax1,ge8,q2,j8,f2]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w5,g0x0,wax1,ge8,q2,j1,f2]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax1,ge8,q2,j1,f2]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax1,ge8,q2,j1,f2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,j1⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,q2,j1]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6,f8⟩|⟨q1,q6,j3,j6,f8⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[h.pay.pos,q1,q0]
     ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q4]
    ·rcases splitMultiple53 hrp (by decide) (-684) with q0|q0
     ·rcases splitMultiple53 hkpe (by decide) (726) with q5|q5
      ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q2,q6,q0,q5]
      ·rcases splitMultiple53 hgap (by decide) (684) with q7|q7
       ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,j3,j6,q5,q7]
       ·rcases splitMultiple53 hkpe (by decide) (727) with q9|q9
        ·linarith only[h.pay.pos,h.q.he.2,h.q.ha,high.eq,g0x0,q2,q6,q7,q9]
        ·rcases splitMultiple53 hgap (by decide) (685) with j2|j2
         ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,j3,j6,q9,j2]
         ·rcases splitMultiple53 hkpe (by decide) (728) with j5|j5
          ·linarith only[h.pay.pos,h.q.he.2,h.q.ha,high.eq,g0x0,q2,q6,j2,j5]
          ·rcases splitMultiple53 hgap (by decide) (686) with j7|j7
           ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,j3,j6,j5,j7]
           ·rcases splitMultiple53 hkpe (by decide) (729) with j9|j9
            ·linarith only[h.pay.pos,h.q.he.2,h.q.ha,high.eq,g0x0,q2,q6,j7,j9]
            ·rcases splitMultiple53 hgap (by decide) (687) with d10x0|d10x0
             ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,j3,j6,j9,d10x0]
             ·rcases splitMultiple53 hkpe (by decide) (730) with d11x0|d11x0
              ·linarith only[h.pay.pos,h.q.he.2,h.q.ha,high.eq,g0x0,q2,q6,d10x0,d11x0]
              ·rcases splitMultiple53 hrp (by decide) (-689) with d12x0|d12x0
               ·rcases splitMultiple53 hkpe (by decide) (731) with d13x0|d13x0
                ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q2,q6,d12x0,d13x0]
                ·rcases splitGap53 h.q.hp (by decide) (1376) with d14x0|d14x0
                 ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q1,j3,j6,d12x0,d13x0,d14x0]
                 ·rcases splitMultiple53 hgap (by decide) (689) with d15x0|d15x0
                  ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,q6,j3,j6,d14x0,d15x0]
                  ·rcases splitMultiple53 hwke (by decide) (4221) with d16x0|d16x0
                   ·linarith only[h.pay.pos,h.q.he.2,h.q.ha,high.eq,g0x0,q2,q6,d15x0,d16x0]
                   ·rcases step53 G (4136) with d17x0|d17x0
                    ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,ya,high.eq,g0x0,g0x1,y,q1,j3,j6,d15x0,d16x0,d17x0]
                    ·rcases splitMultiple53 hwke (by decide) (4222) with d18x0|d18x0
                     ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q2,d17x0,d18x0]
                     ·rcases splitGap53 h.q.hp (by decide) (1378) with d19x0|d19x0
                      ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d17x0,d19x0]
                      ·rcases splitMultiple53 hgap (by decide) (690) with d20x0|d20x0
                       ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,q6,j3,j6,d19x0,d20x0]
                       ·rcases splitMultiple53 hwke (by decide) (4227) with d21x0|d21x0
                        ·linarith only[h.pay.pos,h.q.he.2,h.q.ha,high.eq,g0x0,q2,q6,d20x0,d21x0]
                        ·rcases step53 k (2933) with d22x0|d22x0
                         ·linarith only[h.pay.pos,h.q.he.2,h.q.ha,high.eq,g0x0,q2,q6,d21x0,d22x0]
                         ·rcases splitGap53 h.q.hp (by decide) (1380) with d23x0|d23x0
                          ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,q1,j6,d22x0,d23x0]
                          ·rcases splitMultiple53 hgap (by decide) (691) with d24x0|d24x0
                           ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,q6,j6,d23x0,d24x0]
                           ·rcases step53 k (2937) with d25x0|d25x0
                            ·linarith only[h.pay.pos,h.q.he.2,h.q.ha,high.eq,g0x0,q2,q6,d24x0,d25x0]
                            ·rcases splitMultiple53 hwke (by decide) (4234) with d26x0|d26x0
                             ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q1,j6,d24x0,d25x0,d26x0]
                             ·rcases splitGap53 h.q.hp (by decide) (1382) with d27x0|d27x0
                              ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,q1,j6,d26x0,d27x0]
                              ·rcases splitMultiple53 hgap (by decide) (692) with d28x0|d28x0
                               ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,q6,j6,d27x0,d28x0]
                               ·rcases step53 p (3408) with d29x0|d29x0
                                ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,q2,q6,j6,d28x0,d29x0]
                                ·rcases splitMultiple53 hwke (by decide) (4240) with d30x0|d30x0
                                 ·rcases splitMultiple53 hb0 (by omega) (11) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (129) with d32x0|d32x0
                                   ·linarith only[h.pay.pos,high.eq,g0x0,d26x0,d28x0,d31x0,d32x0]
                                   ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q2,d30x0,d32x0]
                                  ·linarith only[h.pay.pos,hmin,d27x0,d30x0,d31x0]
                                 ·rcases splitGap53 h.q.hp (by decide) (1384) with d31x0|d31x0
                                  ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,q1,j6,d30x0,d31x0]
                                  ·rcases splitMultiple53 hgap (by decide) (693) with d32x0|d32x0
                                   ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,g0x0,g0x1,y,q2,q1,j3,j6,d29x0,d31x0,d32x0]
                                   ·rcases step53 p (3413) with d33x0|d33x0
                                    ·linarith only[h.pay.pos,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,q2,q6,j6,d32x0,d33x0]
                                    ·rcases splitMultiple53 hwke (by decide) (4246) with d34x0|d34x0
                                     ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,q1,d32x0,d33x0,d34x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (130) with d35x0|d35x0
                                      ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q1,q6,j6,d32x0,d34x0,d35x0]
                                      ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q2,q1,j3,j6,d35x0]
               ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q2,q1,j3,j6,d11x0,d12x0]
     ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,q2,q1,q6,j3,j6,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j0,f1,f5,g3⟩
     ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w5,g0x0,g0x1,y,q2,q1,q6,j6,q0]
     ·linarith only[h.pay.pos,h.q.he.2,h.q.hi,high.w2,j3,q0,q4]
    ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,q2,q1,q6,j6]
    ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,q2,q1,q6,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,j1,j8⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,g0x0,y,q2]
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,g0x0,y,q2,j1,j8]
   ·linarith only[h.pay.pos,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hmin,lm,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x100:MixRules62 .psi 256 ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,f7,g7⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·rcases mix with ⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q8,g7,f2]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q8,g7,f2,f6]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases step53 T (513) with q5|q5
      ·rcases splitGap53 h.modT (by decide) (128) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ur,erz,az,hz.hw,q3,q8,q6,q4,q7]
       ·linarith only[un,q5,q7]
      ·rcases splitGap53 h.modT (by decide) (128) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q3,q8,q6,q4,q5,q7]
       ·rcases step53 w (0) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,re,ezr,erz,q3,q8,q4,q7,q9]
        ·rcases splitGap53 h.modT (by decide) (130) with j2|j2
         ·rcases h.uCases with j5|⟨j5,g9,g5,y1,y3⟩
          ·rcases step53 p (440) with j7|j7
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,erz,az,q3,q8,q6,q4,q9,j2,j5,j7]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,erz,az,q3,q8,q6,q4,q9,j5,j7]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q3,q8,q6,q4,q7,j5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,q3,q8,q4,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,ur,ezr,erz,az,hz.hw,q3,q8,q6,q4,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3,y5⟩|⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q8,q2,q4,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,av,ezr,erz,q3,q8,q2,q4,j4,f0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,q6,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,q6,q4,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j6,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q8,q1,q4,q5,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j3,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q3,q8,q1,q4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q3,q8,q1,j6,q4,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero66 with q5|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,g6⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q8,q1,q4,q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q8,q1,q4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q8,q1,q4,q5,q9,g6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q8,q1,j3,j6,q4,q5,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q5,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,g6⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q8,q1,q4,q5,f4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q8,q1,q4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q5,q9,g6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j3,j6,q4,q5,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q5,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,ut,av,erz,q3,q8,q1,j6,q4,q5,q7]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,g6⟩|q9|q9|q9
        ·linarith only[q1,q9]
        ·linarith only[q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q8,q1,j6,q4,q5,q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q8,q1,q4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q5,q9,g6]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j3,j6,q4,q5,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q5,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q7]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,q4,q5,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ue,ezr,erz,q3,q8,q1,q4,q5,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,ezr,erz,q3,q8,q1,j6,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q8,q1,j3,q4,q5,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j3,q4,q5,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,q3,q8,j6,q4,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q8,q1,j3,j6,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,q3,q8,q1,j3,j6,q4,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,q4,q5,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q8,q1,q4,q7,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q1,j6,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q8,q1,q4,j4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j6,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j6,q4,q5]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q8,q1,j6,q4,q5,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j6,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,j6,q4,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j4⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q6,q5]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,q4,q5,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q8,q1,j6,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q8,q1,q4,j4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j6,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j6,q4,q5]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·linarith only[q1,q7]
       ·linarith only[q6,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q8,q1,j6,q4,q5,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q8,q1,j6,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q8,q1,q4,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,q4,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,j6,q4,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,ezr,erz,az,hz.hw,q3,q8,q6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3,y5⟩|⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q8,q2,q4,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,q6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q8,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q8,q1,j3,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,ezr,erz,az,hz.hw,q3,q8,q6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3,y5⟩|⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q8,q2,q4,j4]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,q6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q8,q1,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q8,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q8,q1,j3,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases mix with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1,f5⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q8,q2,j6,q4]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q8,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q8,j1,j8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q8,q2,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,f7⟩|⟨q3,q8,f7⟩|⟨q3,q8⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩
    ·rcases h.fix with q0|⟨q0,q4,j0⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with q5|q5
      ·rcases step53 p (10189) with q7|q7
       ·rcases step53 w (-2566) with q9|q9
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,ie,q7,q9]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j2|j2
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q5,q9,j2]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,av,cm,hg,q8,q2,q6,q0,q5,j2]
       ·rcases step53 w (-2566) with q9|q9
        ·rcases step53 p (10193) with j2|j2
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,uk,lf,q0,q5,q9,j2]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with j5|j5
          ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,cm,hg,lf,q8,q2,q6,q0,q5,j5]
          ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,cm,hg,lf,q8,q2,q6,q0,q5,q9,j5]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j2|j2
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q5,q9,j2]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hK,h.bi,h.cz,ut,cm,hg,ie,q8,q2,q6,q0,q5,q7,j2]
      ·rcases h.bucket hg with q7|⟨q7,f4⟩|⟨q7,f4⟩|⟨q7,f4⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,uv,ie,lf,q8,q6,q0,q5,q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,q8,q6,q0,q5,q7,q9]
       ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lf,q8,q2,q6,q0,q7,f4]
       ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lf,q8,q2,q6,q0,q7,f4]
       ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lf,q8,q2,q6,q0,q7,f4]
     ·linarith only[h.q.hL,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,uk,cm,hg,ie,q8,q2,q6,q4,j0]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q8,q2,q1,j3]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,q2,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,q2,j3]
    ·linarith only[q3,q1]
    ·linarith only[q3,q1]
  ·rcases hf with q2|q2
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q8,q2,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q8,q2,q1,q4,f0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q8,q2,q0,q4,f0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q8,q2,q0,q4,f0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩
     ·linarith only[q3,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q8,q2,j0]
     ·linarith only[q3,q0]
     ·linarith only[q3,q0]
    ·rcases h.bucket hg with q0|⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q2,q1,q4,f0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q2,q0,q4,f0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j4⟩|⟨q5,j4,f0⟩|⟨q5,j4,f0⟩|⟨q5,j4⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q8,q2,q0,q4,f0]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,j1⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·linarith only[q3,q6]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,q3,f7,j1,j3]
    ·linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩
    ·linarith only[q2,q1]
    ·linarith only[q2,q6]
    ·linarith only[q2,q1]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,f7,q2,q6]
  ·rcases costs53 mix hp with ⟨q2,j1⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,j1]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,f7,j1]
  ·rcases costs53 mix hp with ⟨q2,j1⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,j1]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,q8,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have w8:=h.q.ha;have m1:=h.cz;have m3:=h.b0;have m4:=h.so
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
   ·rcases nu2 with q2|q2
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,hL,wax1,q2,q0,q4]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,q1,q4,f1]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,q1,q4,f1]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,q1,q0,j0]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,hL,wax0,wax1,q1,q4]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,q1,q4,f1]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,q1,q4,f1]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,q1,q0,j0]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,hL,wax1,q2,q5,j4]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,q0,j4,f3]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,q0,j4,f3]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,q0,q5,f0]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,hL,wax1,q2,q5,j4]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,q0,j4,f3]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,q0,j4,f3]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,q0,q5,f0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,q1,q0,f0]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,q1,q0,f0]
   ·rcases nu2 with q2|q2
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q0,q4]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q0,f1]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,wax3,q1,f1]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax3,q1,q0,j0]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q0,q4]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,wax3,q1,f1]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,wax3,q1,f1]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax3,q1,q0,j0]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j4]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,f3]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,wax3,q0,f3]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax3,q0,q5,f0]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j4]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,f3]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,f3]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax3,q0,q5,f0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax3,q1,q0,f0]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax3,q1,q0,f0]
   ·rcases nu2 with q2|q2
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q0,q4]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q0,f1]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q0,f1]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax3,q1,q0,j0]
     ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q5,j4]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q5,f3]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax1,wax3,q2,q0,f3]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax3,q2,q0,q5,f0]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[hg,q4,q5]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax3,q1,q0,f0]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j4]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,f3]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax1,wax3,q0,f3]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax3,q0,q5,f0]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,j4]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax1,wax3,q2,q5,f3]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,ie,hs,g0x0,wax1,wax3,q2,q1,f3]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,ie,hs,g0x0,wax3,q2,q1,q5,f0]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax3,q1,q0,f0]
      ·rcases eqn2 with ⟨q5,j4⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax3,q1,q0,f0]
   ·rcases nu2 with q2|q2
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax2,q2,q0,q4]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax2,q2,q0,f1]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax2,q2,q0,f1]
      ·linarith only[w3,t8,w6,h.q.hs,h.bi,m1,t7,t4,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q2,j0]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax2,q2,q0,q4]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax2,q2,q0,f1]
      ·linarith only[w3,t8,w6,w0,w8,m3,m4,m1,t7,t4,av,hg,hs,wax0,wax2,q2,q0,f1]
      ·linarith only[w3,t8,w6,h.q.hs,h.bi,m1,t7,t4,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q2,j0]
    ·rcases nu with q1|q1
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax2,q2,q0,q4]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax2,q2,q0,f1]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax2,q2,q0,f1]
      ·linarith only[w3,t8,w6,h.q.hs,h.bi,m1,t7,t4,av,uk,ur,hs,rv,lmu,g0x0,wax2,q1,j0]
     ·rcases eqn2 with ⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax2,q2,q0,q4]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax2,q2,q0,f1]
      ·linarith only[w3,t8,w6,m3,m4,m1,t7,ut,uv,hg,ie,hs,wax0,wax2,q2,q0,f1]
      ·linarith only[w3,t8,w6,h.bi,m1,t7,t4,ut,uk,ur,hs,rv,g0x0,wax0,wax2,j0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q1|q1
    ·linarith only[t8,w6,w0,w8,m3,m4,m1,t7,t4,av,cm,hs,hL,lmu2,g0x0,y2,y,q2,q1]
    ·linarith only[t8,w6,w8,m3,m4,m1,t7,t4,av,ue,cm,ie,hk,lmu2,g0x0,y2,y,q2,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q6⟩
    ·rcases nu with q0|q0
     ·linarith only[t8,w6,w0,w8,m3,m4,m1,t7,t4,av,cm,hk,lmu,g0x0,y2,y,q2,q1,q0]
     ·linarith only[w6,m3,m4,m1,t7,um,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,q2,q1,q0]
    ·rcases nu with q0|q0
     ·linarith only[t8,w6,w8,m3,m4,m1,t7,t4,av,ue,cm,ie,hs,lmu,g0x0,y2,y,q6,q0]
     ·linarith only[w6,h.bi,m1,t7,ut,uk,ur,cm,ie,hs,rv,g0x0,y2,y,q2,q1,q6,q0]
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
   ·rcases extra with ⟨q2,j1,j8,f2⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8,_⟩|⟨q2,j1⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j8]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,j1,j8,f2⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8,_⟩|⟨q2,j1⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases step53 r (230) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (114) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q1,q0]
     ·rcases h.vCases with q0|⟨q0,q4,j0,f1,f5,g3⟩
      ·rcases h.uCases with q5|⟨q5,j4,f0,f3,y5⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q7|q7
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,j1,q1,q0,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,j1,q0,q5,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,j1,q0,j4,f0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with q5|q5
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q4,f1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,j1,q0,q4,g3,q5]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,j1,j8,f2⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8,_⟩|⟨q2,j1⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax3,f2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,j1,j8,f2⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8⟩|⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8⟩|⟨q2,j1,j8,_⟩|⟨q2,j1⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (89) with q1|q1
     ·rcases step53 k (165) with q0|q0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·rcases step53 i (0) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,hg,ie,high.eq,wax0,wax2,j8,q0,q5]
     ·rcases h.uCases with q0|⟨q0,q4,j0,f1,f5⟩
      ·rcases h.highCash64 high with ⟨q5,j4⟩|q5|⟨q5,j4,f0,f3⟩|⟨q5,j4,f0,f3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·linarith only[q0,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax2,j8,q1,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,j8,q1,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax2,j8,q0,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax2,j8,q0,f0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,j8,q4,j0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1,j8,f2,f6⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q2,q1]
     ·rcases extra with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0,_⟩|⟨q0,q4⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases splitGap53 h.q.hp (by decide) (85) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (87) with q7|q7
        ·rcases step53 r (170) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
         ·rcases h.vCases with j2|⟨j2,g2,g0,g8,g1,y0⟩
          ·rcases h.uCases with j5|⟨j5,g9,g5,y1,y3⟩
           ·rcases splitGap53 h.modT (by decide) (86) with j7|j7
            ·rcases step53 p (322) with j9|j9
             ·rcases step53 k (213) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q5,q9,j2,j5,j7,d10x0]
              ·linarith only[h.q.he.2,h.q.hi,un,high.eq,g0x0,wax0,q6,q5,j7,j9,d10x0]
             ·rcases step53 k (213) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q5,q9,j2,j5,j9,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax1,wax2,q6,q0,j0,q5,q9,j2,j5,j7,d10x0]
            ·rcases step53 a (0) with j9|j9
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,wax2,q6,q0,j0,q5,q7,q9,j2,j5,j9]
             ·rcases step53 b (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q5,q7,q9,j2,j5,j9,d10x0]
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q5,q7,q9,j2,j5,d10x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,g5]
          ·linarith only[q2,g1]
        ·rcases step53 r (170) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
         ·rcases h.vCases with j2|⟨j2,g2,g0,g8,g1,y0⟩
          ·rcases h.uCases with j5|⟨j5,g9,g5,y1,y3⟩
           ·rcases step53 p (286) with j7|j7
            ·rcases step53 b (0) with j9|j9
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q5,q9,j7,d10x0]
              ·rcases step53 T (355) with d11x0|d11x0
               ·rcases step53 p (271) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q6,q5,q9,d11x0,d12x0]
                ·rcases step53 k (212) with d13x0|d13x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d13x0]
                 ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,q6,q5,j7,d10x0,d11x0,d13x0]
               ·rcases step53 k (212) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q9,j2,j5,j9,d10x0,d12x0]
             ·rcases step53 T (355) with d10x0|d10x0
              ·rcases step53 p (271) with d11x0|d11x0
               ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q6,q5,q9,d10x0,d11x0]
               ·rcases step53 k (212) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.he.2,h.bi,un,high.eq,g0x0,wax0,q6,q5,j7,j9,d10x0,d12x0]
              ·rcases step53 k (212) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q5,q9,j2,j5,j9,d11x0]
            ·rcases step53 b (0) with j9|j9
             ·rcases step53 i (0) with d10x0|d10x0
              ·rcases step53 k (213) with d11x0|d11x0
               ·linarith only[lm,high.eq,g0x0,wax0,q5,q9,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,wax2,q0,j0,q5,q7,q9,j2,j5,j9,d11x0]
              ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j0,q7,q9,j2,j5,j7,j9,d10x0]
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j0,q5,q7,q9,j2,j5,j7,j9]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,g5]
          ·linarith only[un,q7,g1]
       ·rcases h.vCases with q7|⟨q7,f4,y8,y9,y4,o0⟩
        ·rcases h.uCases with q9|⟨q9,g6,y6,o5,o6⟩
         ·rcases step53 p (304) with j2|j2
          ·rcases step53 T (340) with j5|j5
           ·rcases step53 k (213) with j7|j7
            ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q6,j2,j5,j7]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q7,q9,j2,j5,j7]
           ·rcases step53 k (213) with j7|j7
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,j0,q5,q9,j7]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q5,q7,q9,j2,j7]
          ·rcases step53 k (213) with j5|j5
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,j0,q5,q9,j2,j5]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q5,q7,q9,j5]
         ·rcases step53 k (213) with j2|j2
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j5|j5
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q5,j2,j5]
           ·rcases step53 r (172) with j7|j7
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,q5,j5,j7]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q6,j0,q7,j2,j7]
          ·rcases step53 r (172) with j5|j5
           ·linarith only[hg,high.eq,wax0,y6,j2,j5]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,q6,j0,q7,j2,j5]
        ·linarith only[q2,y4]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q0|q0
      ·rcases step53 r (170) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j1,q5]
       ·rcases h.vCases with q7|⟨q7,f4,y8,y9,y4,o0⟩
        ·rcases step53 p (798) with q9|q9
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j1,f2,q0,q9]
         ·rcases step53 k (213) with j2|j2
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,j8,j3,q0,q5,q7,q9,j2]
          ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,q2,f2,q1,j3,q0,q5,q7,j2]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q7,f4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,j1,j8,f2,j3,q0]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·rcases h.vCases with q0|⟨q0,q4,j0,f1,f5,g3⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 k (213) with q7|q7
        ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,j1,q0,q7]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,f2,j3,q0,q5,q7]
       ·linarith only[h.q.he.2,h.bi,j1,q0,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j8,q0,q4]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j1,f2,j3]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[wax0,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,j1,f2,j3]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1,j8,f2,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q2,q1]
      ·rcases extra with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0,_⟩|⟨q0,q4⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·rcases splitGap53 h.q.hp (by decide) (85) with q5|q5
        ·rcases splitGap53 h.modT (by decide) (215) with q7|q7
         ·rcases step53 r (170) with q9|q9
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
          ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q4,q5,q7,q9]
         ·rcases step53 r (170) with q9|q9
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
          ·rcases h.vCases with j2|⟨j2,g2,g0,g8,g1,y0⟩
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,y7,q6,q4,q5,q9,j2]
           ·linarith only[un,q7,g1]
        ·rcases h.vCases with q7|⟨q7,f4,y8,y9,y4,o0⟩
         ·rcases h.uCases with q9|⟨q9,g6,y6,o5,o6⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,y7,q6,q4,q5,q7,q9]
          ·rcases step53 k (277) with j2|j2
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,q6,q4,q5,j2]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,eq7,y7,q6,q4,q7,y6,j2]
         ·linarith only[q2,y4]
     ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q2,j1,f2,q6]
     ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q2,f2,q6]
     ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,j1,f2,q6]
     ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,j1,f2,q6]
    ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2⟩|⟨q2,j1,j8,f2,f6⟩|⟨q2,j1,j8,f2,f6⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q2,q1]
      ·rcases extra with ⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0⟩|⟨q0,q4⟩|⟨q0,q4,j0,f1⟩|⟨q0,q4,j0⟩|⟨q0,q4,j0,_⟩|⟨q0,q4⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q4]
     ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q2,j1,f2,q6]
     ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q2,f2,q6]
     ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,j1,f2,q6]
     ·rcases extra with ⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3⟩|⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3⟩|⟨q1,q6,j3,_⟩|⟨q1,q6⟩
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[ge8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,j1,f2,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q2|⟨q2,j1⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q2,j1]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6⟩|⟨q1,q6,j3,j6,f8⟩|⟨q1,q6,j3,j6,f8⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q4]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q1,q6,j6]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,q2,q1,j6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q2,q1,q6,j6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q2,q1,q6,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q2|⟨q2,j1,j8⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2,j1]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
