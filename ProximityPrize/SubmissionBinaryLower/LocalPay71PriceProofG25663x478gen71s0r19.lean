import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section ProofsLocalPay71PriceProofG25663x478gen71s0r19
set_option linter.all false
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
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,un,ut,ue,erz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,hmin,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,uk,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (172) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,z0x0,z0x1,d0x0,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d2x0,d3x0]
      ·rcases step53 k (122) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d3x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (17) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,z0x0,z0x1,d0x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,d0x0,d3x0,d6x0,d6x1,d6x5]
        ·rcases step53 k (129) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d5x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (18) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,z0x0,z0x1,d0x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,d0x0,d5x0,d8x0,d8x1,d8x5]
          ·rcases splitGap53 h.q.hp (by decide) (166) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d7x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (19) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d8x0,d9x0]
            ·rcases splitMultiple53 hwke (by decide) (215) with d10x0|d10x0
             ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (20) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d10x0,d11x0]
              ·rcases splitGap53 h.q.hp (by decide) (184) with d12x0|d12x0
               ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (21) with d13x0|d13x0
                ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d12x0,d13x0]
                ·rcases step53 k (158) with d14x0|d14x0
                 ·rcases step53 i (0) with d15x0|d15x0
                  ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d13x0,d14x0,d15x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d13x0,d15x0]
                 ·rcases splitMultiple53 h.hd (by decide) (22) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d14x0,d15x0]
                  ·rcases step53 k (165) with d16x0|d16x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (23) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,z0x0,z0x1,d0x0,d16x0,d17x0,d18x0]
                     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,d0x0,d15x0,d18x0,d18x1,d18x5]
                    ·rcases splitGap53 h.q.hp (by decide) (210) with d18x0|d18x0
                     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (24) with d19x0|d19x0
                      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d18x0,d19x0]
                      ·rcases splitMultiple53 hwke (by decide) (269) with d20x0|d20x0
                       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (25) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d20x0,d21x0]
                        ·rcases splitGap53 h.q.hp (by decide) (228) with d22x0|d22x0
                         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (26) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d22x0,d23x0]
                          ·rcases step53 k (194) with d24x0|d24x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d23x0,d24x0]
                           ·rcases splitMultiple53 h.hd (by decide) (27) with d25x0|d25x0
                            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d24x0,d25x0]
                            ·rcases step53 k (201) with d26x0|d26x0
                             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (28) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d26x0,d27x0]
                              ·rcases splitGap53 h.q.hp (by decide) (254) with d28x0|d28x0
                               ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d27x0,d28x0]
                               ·rcases splitMultiple53 h.hd (by decide) (29) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d28x0,d29x0]
                                ·rcases splitMultiple53 hwke (by decide) (323) with d30x0|d30x0
                                 ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d29x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (30) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d30x0,d31x0]
                                  ·rcases splitGap53 h.q.hp (by decide) (272) with d32x0|d32x0
                                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d31x0,d32x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (31) with d33x0|d33x0
                                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d32x0,d33x0]
                                    ·rcases step53 k (230) with d34x0|d34x0
                                     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d33x0,d34x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (32) with d35x0|d35x0
                                      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d34x0,d35x0]
                                      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d35x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hmin,z0x0,z0x1,d0x0,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[hmin,z0x0,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,lmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hmin,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hmin,hk,hL,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,ue,cm,hmin,hk,rv,lmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 htri (by decide) (11) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,high.eq,wax0,d1x0]
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases splitMultiple53 hgap (by decide) (38) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,hg,ie,high.eq,wax0,wax2,d0x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,d0x0,d2x0,d4x0]
      ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
       ·rcases splitMultiple53 hkpe (by decide) (44) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (17) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d0x0,d2x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,hg,high.eq,wax0,wax2,d0x0,d2x0,d5x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax2,d0x1,d0x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,hmin,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exfalso;linarith only[d0x0,d3x0]
       ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0]
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 p (1682) with d7x0|d7x0
           ·rcases step53 w (341) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,yn,ya,hmin,hg,high.eq,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d8x0,d9x0]
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·exfalso;linarith only[high.eq,g0x0,d4x0,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d14x0]
                  ·rcases step53 k (253) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0,d14x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hkpe (by decide) (67) with d17x0|d17x0
                     ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hrp (by decide) (-57) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                        ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                         ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases step53 k (293) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0,d21x0,d22x0]
                          ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                            ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (64) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d7x0,d25x0,d26x0]
                              ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                               ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                                ·exfalso;linarith only[h.q.he.2,wax0,d26x0,d27x0,d28x0]
                                ·rcases step53 w (533) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (25) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 hkpe (by decide) (87) with d31x0|d31x0
                                   ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (26) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (90) with d33x0|d33x0
                                     ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d32x0,d33x0]
                                     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0,d33x0]
                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d7x0,d18x0,d19x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d7x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d7x0,d9x0,d10x0]
           ·rcases step53 w (341) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hmin,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0,d6x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d8x0,d9x0]
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·exfalso;linarith only[high.eq,g0x0,d4x0,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d14x0]
                  ·rcases step53 p (2002) with d15x0|d15x0
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d20x0,d21x0,d22x0]
                          ·rcases step53 k (293) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d15x0,d22x0,d23x0]
                           ·rcases splitMultiple53 h.hd (by decide) (22) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (77) with d25x0|d25x0
                             ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d24x0,d25x0]
                             ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d25x0,d26x0]
                              ·rcases splitMultiple53 hgap (by decide) (64) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d15x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hkpe (by decide) (81) with d28x0|d28x0
                                ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                                 ·exfalso;linarith only[h.q.he.2,wax0,d27x0,d28x0,d29x0]
                                 ·rcases step53 w (533) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 hkpe (by decide) (87) with d32x0|d32x0
                                    ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 h.hd (by decide) (26) with d33x0|d33x0
                                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d32x0,d33x0]
                                     ·rcases splitMultiple53 hkpe (by decide) (90) with d34x0|d34x0
                                      ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d33x0,d34x0]
                                      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d15x0,d34x0]
                        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d15x0,d19x0,d20x0]
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d20x0,d21x0,d22x0]
                          ·rcases step53 p (2322) with d23x0|d23x0
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d22x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d23x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·exfalso;linarith only[h.q.he.2,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d33x0,d34x0]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d23x0,d35x0]
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d22x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·exfalso;linarith only[h.q.he.2,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0,d6x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d33x0,d34x0]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d35x0]
                        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0,d19x0,d20x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0,d9x0,d10x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,um,hmin,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x2]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x0,d4x0]
     ·exfalso;linarith only[d0x0,d1x4]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 e (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (828) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d3x0,d5x0]
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hi,d0x1,d1x0,d4x0]
        ·rcases step53 w (341) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d5x0,d6x0]
          ·rcases splitMultiple53 hrp (by decide) (-46) with d7x0|d7x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
            ·exfalso;linarith only[high.eq,g0x0,d2x0,d7x0,d8x0]
            ·rcases splitMultiple53 hrp (by decide) (-49) with d9x0|d9x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
              ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d9x0,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
               ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d9x0,d10x0,d11x0]
               ·rcases step53 k (253) with d12x0|d12x0
                ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d11x0,d12x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (67) with d14x0|d14x0
                  ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hrp (by decide) (-57) with d16x0|d16x0
                    ·rcases splitMultiple53 hkpe (by decide) (71) with d17x0|d17x0
                     ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                      ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d16x0,d17x0,d18x0]
                      ·rcases step53 k (293) with d19x0|d19x0
                       ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d18x0,d19x0]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d19x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (77) with d21x0|d21x0
                         ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d21x0,d22x0]
                          ·rcases splitMultiple53 hgap (by decide) (64) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (81) with d24x0|d24x0
                            ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                             ·exfalso;linarith only[h.q.he.2,wax0,d23x0,d24x0,d25x0]
                             ·rcases step53 w (533) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hkpe (by decide) (87) with d28x0|d28x0
                                ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 hkpe (by decide) (90) with d30x0|d30x0
                                  ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d29x0,d30x0]
                                  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0,d30x0]
                    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d15x0,d16x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d6x0,d7x0]
      ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,av,hmin,lm,high.w5,g0x0,wax0,y7,d0x0,d1x0,d2x0]
       ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
        ·exfalso;linarith only[d0x0,d3x0]
        ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,d1x0,d2x0,d5x0]
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 w (341) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hmin,hg,high.eq,wax0,y7,d1x0,d2x0,d6x0,d7x0]
            ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d6x0,d7x0,d8x0]
             ·rcases splitMultiple53 hkpe (by decide) (74) with d9x0|d9x0
              ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d8x0,d9x0]
              ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
               ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,y7,d1x0,d2x0,d6x0,d9x0,d10x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d11x0|d11x0
                ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
                 ·exfalso;linarith only[high.eq,g0x0,d4x0,d11x0,d12x0]
                 ·rcases step53 w (405) with d13x0|d13x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,y7,d1x0,d2x0,d6x0,d12x0,d13x0]
                  ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d6x0,d13x0,d14x0]
                   ·rcases splitMultiple53 hrp (by decide) (-54) with d15x0|d15x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                     ·exfalso;linarith only[high.eq,g0x0,d4x0,d15x0,d16x0]
                     ·rcases splitMultiple53 hkpe (by decide) (91) with d17x0|d17x0
                      ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d16x0,d17x0]
                      ·rcases splitMultiple53 hgap (by decide) (56) with d18x0|d18x0
                       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d6x0,d17x0,d18x0]
                       ·rcases splitMultiple53 h.hd (by decide) (21) with d19x0|d19x0
                        ·exfalso;linarith only[high.eq,g0x0,d4x0,d18x0,d19x0]
                        ·rcases step53 k (381) with d20x0|d20x0
                         ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d4x0,d5x0,d6x0,d19x0,d20x0]
                         ·rcases splitMultiple53 h.hd (by decide) (22) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,eq7,y7,d1x0,d2x0,d6x0,d20x0,d21x0]
                          ·rcases splitMultiple53 hkpe (by decide) (100) with d22x0|d22x0
                           ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d21x0,d22x0]
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d23x0|d23x0
                            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,y7,d1x0,d2x0,d6x0,d22x0,d23x0]
                            ·rcases splitMultiple53 hgap (by decide) (64) with d24x0|d24x0
                             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x0,d23x0,d24x0]
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                              ·exfalso;linarith only[high.eq,g0x0,d4x0,d24x0,d25x0]
                              ·rcases step53 k (433) with d26x0|d26x0
                               ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d4x0,d5x0,d6x0,d25x0,d26x0]
                               ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,eq7,y7,d1x0,d2x0,d6x0,d26x0,d27x0]
                                ·rcases splitMultiple53 hkpe (by decide) (113) with d28x0|d28x0
                                 ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d27x0,d28x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,y7,d1x0,d2x0,d6x0,d28x0,d29x0]
                                  ·rcases splitMultiple53 hgap (by decide) (72) with d30x0|d30x0
                                   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x0,d29x0,d30x0]
                                   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d4x0,d5x0,d6x0,d30x0]
                    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x0,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x0,d10x0,d11x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,um,hmin,high.eq,high.w5,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x2]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,high.eq,high.w2,g0x0,wax0,y7,d2x0,d4x0]
      ·exfalso;linarith only[d0x0,d1x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 e (0) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,y7,d0x0,d0x2,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,wax0,y7,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
       ·rcases step53 p (2108) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·exfalso;linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d4x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d0x3,d1x0,d3x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d3x0,d5x0]
        ·rcases step53 e (0) with d4x0|d4x0
         ·exfalso;linarith only[h.q.hi,d0x1,d1x0,d4x0]
         ·rcases step53 k (277) with d5x0|d5x0
          ·exfalso;linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d5x0]
          ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d1x0,d5x0,d6x0]
           ·rcases splitMultiple53 hkpe (by decide) (74) with d7x0|d7x0
            ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d6x0,d7x0]
            ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x0,d7x0,d8x0]
             ·rcases splitMultiple53 hrp (by decide) (-49) with d9x0|d9x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d10x0|d10x0
               ·exfalso;linarith only[high.eq,g0x0,d2x0,d9x0,d10x0]
               ·rcases step53 w (405) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,y7,d0x0,d1x0,d10x0,d11x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d12x0|d12x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d11x0,d12x0]
                 ·rcases splitMultiple53 hrp (by decide) (-54) with d13x0|d13x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d14x0|d14x0
                   ·exfalso;linarith only[high.eq,g0x0,d2x0,d13x0,d14x0]
                   ·rcases splitMultiple53 hkpe (by decide) (91) with d15x0|d15x0
                    ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d14x0,d15x0]
                    ·rcases splitMultiple53 hgap (by decide) (56) with d16x0|d16x0
                     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d14x0,d16x0]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                      ·exfalso;linarith only[high.eq,g0x0,d2x0,d16x0,d17x0]
                      ·rcases step53 k (381) with d18x0|d18x0
                       ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d17x0,d18x0]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d1x0,d18x0,d19x0]
                        ·rcases splitMultiple53 hkpe (by decide) (100) with d20x0|d20x0
                         ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d19x0,d20x0]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,d0x0,d1x0,d20x0,d21x0]
                          ·rcases splitMultiple53 hgap (by decide) (64) with d22x0|d22x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d21x0,d22x0]
                           ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                            ·exfalso;linarith only[high.eq,g0x0,d2x0,d22x0,d23x0]
                            ·rcases step53 k (433) with d24x0|d24x0
                             ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d23x0,d24x0]
                             ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d1x0,d24x0,d25x0]
                              ·rcases splitMultiple53 hkpe (by decide) (113) with d26x0|d26x0
                               ·exfalso;linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d25x0,d26x0]
                               ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,d0x0,d1x0,d26x0,d27x0]
                                ·rcases splitMultiple53 hgap (by decide) (72) with d28x0|d28x0
                                 ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d27x0,d28x0]
                                 ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d2x0,d4x0,d28x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,y7,d0x0,d1x0,d4x0,d12x0,d13x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d8x0,d9x0]
       ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d2x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x0,d3x0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d1x0,d4x0]
       ·rcases step53 r (341) with d5x0|d5x0
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,av,hmin,lm,high.w2,g0x0,g0x1,y,d0x0,d3x0,d5x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,um,hmin,lm,high.eq,high.w5,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x2]
         ·rcases splitMultiple53 hgre (by decide) (1) with d7x0|d7x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d2x0,d3x0,d6x0,d8x0]
           ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
            ·rcases step53 k (385) with d10x0|d10x0
             ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d6x0,d7x0,d8x0,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d3x0,d7x0,d8x0,d9x0,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
                ·exfalso;linarith only[high.eq,g0x0,d7x0,d12x0,d13x0]
                ·rcases splitMultiple53 hgap (by decide) (101) with d14x0|d14x0
                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                  ·exfalso;linarith only[high.eq,g0x0,d7x0,d14x0,d15x0]
                  ·rcases step53 p (1042) with d16x0|d16x0
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d15x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·exfalso;linarith only[high.eq,g0x0,d0x0,d7x0,d8x0,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d9x0,d16x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d16x0,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·exfalso;linarith only[high.eq,g0x0,d7x0,d21x0,d22x0]
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d23x0,d24x0]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·exfalso;linarith only[high.eq,g0x0,d0x0,d7x0,d8x0,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d9x0,d16x0,d25x0,d26x0]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·exfalso;linarith only[high.eq,g0x0,d7x0,d27x0,d28x0]
                               ·rcases step53 k (589) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d28x0,d29x0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d29x0,d30x0]
                                 ·rcases splitMultiple53 hrp (by decide) (-145) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (27) with d32x0|d32x0
                                   ·exfalso;linarith only[high.eq,g0x0,d7x0,d31x0,d32x0]
                                   ·rcases splitMultiple53 hrp (by decide) (-150) with d33x0|d33x0
                                    ·rcases splitMultiple53 h.hd (by decide) (28) with d34x0|d34x0
                                     ·exfalso;linarith only[high.eq,g0x0,d7x0,d33x0,d34x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d34x0]
                                    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d16x0,d32x0,d33x0]
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d16x0,d30x0,d31x0]
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d16x0,d26x0,d27x0]
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d15x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d3x0,d7x0,d8x0,d9x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·exfalso;linarith only[high.eq,g0x0,d0x0,d7x0,d8x0,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d9x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·exfalso;linarith only[high.eq,g0x0,d7x0,d21x0,d22x0]
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d3x0,d7x0,d8x0,d9x0,d23x0,d24x0]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·exfalso;linarith only[high.eq,g0x0,d0x0,d7x0,d8x0,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d9x0,d25x0,d26x0]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·exfalso;linarith only[high.eq,g0x0,d7x0,d27x0,d28x0]
                               ·rcases step53 p (1362) with d29x0|d29x0
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d28x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d4x1,d7x0,d8x0,d9x0,d29x0,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·exfalso;linarith only[high.eq,g0x0,d7x0,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·exfalso;linarith only[high.eq,g0x0,d7x0,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d7x0,d8x0,d9x0,d29x0,d35x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d29x0,d33x0,d34x0]
                                   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d29x0,d31x0,d32x0]
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d28x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d3x0,d7x0,d8x0,d9x0,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·exfalso;linarith only[high.eq,g0x0,d7x0,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·exfalso;linarith only[high.eq,g0x0,d7x0,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d35x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,high.w5,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d33x0,d34x0]
                                   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d31x0,d32x0]
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,high.w5,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d26x0,d27x0]
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,um,high.eq,high.w5,g0x0,g0x1,y,d0x0,d2x0,d3x0,d6x0,d8x0,d9x2]
          ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d6x0,d7x0]
     ·exfalso;linarith only[d1x0,d2x4]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hrp (by decide) (-86) with d3x0|d3x0
      ·rcases splitMultiple53 hkpe (by decide) (91) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d3x0,d4x0]
       ·rcases splitMultiple53 hrp (by decide) (-87) with d5x0|d5x0
        ·rcases splitMultiple53 hkpe (by decide) (92) with d6x0|d6x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d1x1,d5x0,d6x0]
         ·rcases splitMultiple53 hrp (by decide) (-88) with d7x0|d7x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d7x0,d8x0]
           ·rcases step53 e (0) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d8x0,d9x0]
            ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x2,d2x0,d8x0,d9x0]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d2x0,d6x0,d7x0]
        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,g0x1,y,d0x0,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (341) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.ha,hmin,lm,g0x0,d1x1,d2x0,d3x0]
      ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitMultiple53 hgre (by decide) (1) with d5x0|d5x0
        ·rcases step53 p (428) with d6x0|d6x0
         ·rcases step53 k (385) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d4x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d1x3,d2x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x3,d2x0,d6x0,d8x0]
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hi,d1x1,d2x0,d7x0]
          ·rcases step53 k (385) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d4x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x0,d5x0,d7x0,d8x0,d9x0]
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
              ·exfalso;linarith only[high.eq,g0x0,d5x0,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (101) with d12x0|d12x0
               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                ·exfalso;linarith only[high.eq,g0x0,d5x0,d12x0,d13x0]
                ·rcases step53 k (453) with d14x0|d14x0
                 ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x0,d5x0,d7x0,d14x0,d15x0]
                  ·rcases splitMultiple53 hkpe (by decide) (119) with d16x0|d16x0
                   ·exfalso;linarith only[high.eq,g0x0,d0x0,d5x0,d7x0,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d16x0,d17x0]
                    ·rcases splitMultiple53 hgap (by decide) (117) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                      ·exfalso;linarith only[high.eq,g0x0,d5x0,d18x0,d19x0]
                      ·rcases step53 k (521) with d20x0|d20x0
                       ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x0,d5x0,d7x0,d20x0,d21x0]
                        ·rcases splitMultiple53 hkpe (by decide) (136) with d22x0|d22x0
                         ·exfalso;linarith only[high.eq,g0x0,d0x0,d5x0,d7x0,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d22x0,d23x0]
                          ·rcases splitMultiple53 hrp (by decide) (-134) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                            ·exfalso;linarith only[high.eq,g0x0,d5x0,d24x0,d25x0]
                            ·rcases step53 k (589) with d26x0|d26x0
                             ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x0,d5x0,d7x0,d26x0,d27x0]
                              ·rcases splitMultiple53 hrp (by decide) (-145) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                                ·exfalso;linarith only[high.eq,g0x0,d5x0,d28x0,d29x0]
                                ·rcases splitMultiple53 hrp (by decide) (-150) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with d31x0|d31x0
                                  ·exfalso;linarith only[high.eq,g0x0,d5x0,d30x0,d31x0]
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d5x0,d7x0,d31x0]
                                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d29x0,d30x0]
                               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d27x0,d28x0]
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d23x0,d24x0]
        ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d1x1,d5x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d2x1,d2x2]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,y,d0x0,d0x1,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x478gen71s0r19

section ProofsLocalPay72PriceProofG25663x474taltr5
set_option linter.all false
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,un,ez,ezr,z0x0,z0x1,z0x2,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·rcases step53 e (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,hmin,ez,ezr,hz.hw,z0x0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,hmin,ezr,erz,az,hz.hw,z0x0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,hmin,ezr,z0x0,d1x2,d1x3,d2x0]
     ·rcases splitMultiple53 hwke (by decide) (426) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,erz,z0x0,d1x0,d2x0,d3x0]
      ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,ez,hz.hw,z0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,d1x0,d2x0,d4x0,d5x0]
        ·rcases step53 a (690) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,z0x0,d1x0,d2x0,d4x0,d6x0]
         ·rcases splitMultiple53 hwke (by decide) (430) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x0,d4x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (172) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.floor,ut,ez,erz,z0x0,d1x0,d2x0,d8x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,z0x0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,erz,az,z0x0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,hz.hw,z0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ez,az,hz.hw,z0x0,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,ez,ezr,z0x0,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,d0x0,d1x0,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,rb,hmin,ezr,erz,hz.hw,z0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,rb,hmin,ez,ezr,az,hz.hw,z0x0]
  ·rcases h.cash67 with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,d1x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d0x0,d4x0]
       ·rcases step53 k (-1) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,hmin,z0x0,d0x0,d1x0,d5x0]
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,z0x0,d0x0,d2x0,d3x0,d5x0,d6x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,hmin,z0x0,d0x0,d1x0,d3x0,d4x1,d6x0,d7x0]
          ·rcases step53 w (0) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,z0x0,d0x0,d1x0,d3x0,d6x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,hmin,ez,z0x0,d0x0,d6x0,d8x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.floor,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.floor,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2,d4x3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,d2x0,d3x0,d3x3,d3x5,ve]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,z0x0,d0x0,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,d2x0,d2x1,d3x0,d3x5,ve]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitMultiple53 hwke (by decide) (-1) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,ez,kwz,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,hmin,ez,z0x0,d0x0,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[d0x0,d3x4]
    ·rcases splitMultiple53 hwke (by decide) (-1) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,ez,kwz,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,uv,uk,hmin,ez,z0x0,d0x1,d1x0,d1x2,d2x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hmin,ie,gr,her,z0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hmin,ie,gr,her,z0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hmin,ie,ef,gr,her,hw]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,z0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,hX,lmu,wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hmin,hg,ie,hk,hL,hX,wax0,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hmin,hg,hk,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,lmu,xmu,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hmin,hg,ie,hk,lmu,wax0,wax2,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·rcases step53 w (1) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ie,hs,g0x0,wax0,wax1,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,re,ut,hmin,hk,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,hmin,hk,g0x0,wax0,wax1,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,hmin,hk,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·rcases splitGap53 h.modT (by decide) (1) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,hmin,hk,g0x0,wax0,wax1,d0x0,d1x1,d2x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ue,hmin,hk,g0x0,wax0,wax1,d2x0,d3x0]
    ·have vr:=hv d0x0
     linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,hs,g0x0,wax0,wax1,d0x0,d0x5,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,hk,hX,lmu,xmu,g0x0,d0x0]
   ·linarith only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,uk,ue,cm,hmin,ie,hk,lmu,xmu,g0x0,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-101) with d0x0|d0x0
    ·rcases splitMultiple53 hkpe (by decide) (334) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
     ·rcases splitMultiple53 hgap (by decide) (309) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (335) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,ie,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 hgre (by decide) (-102) with d4x0|d4x0
        ·rcases splitMultiple53 hwke (by decide) (2023) with d5x0|d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d4x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d2x0,d6x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d2x0,d6x1,d6x2]
         ·rcases step53 G (2076) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,high.eq,wax0,wax1,d5x0,d6x0]
          ·rcases splitMultiple53 hwke (by decide) (2024) with d7x0|d7x0
           ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d6x0,d7x0]
           ·rcases splitGap53 h.q.hp (by decide) (726) with d8x0|d8x0
            ·exfalso;linarith only[hg,high.eq,wax0,d4x0,d7x0,d8x0]
            ·rcases splitMultiple53 hgap (by decide) (312) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d8x0,d9x0]
             ·rcases splitMultiple53 hgre (by decide) (-103) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d10x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d9x0,d10x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d3x0,d4x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0,wax1,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.modT (by decide) (686) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d2x0,d3x0]
       ·rcases step53 r (1366) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hmin,hg,ie,lm,d3x2,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x0,d4x0]
      ·rcases splitMultiple53 h4 (by decide) (768) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d2x0,d3x0]
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d3x0,d4x0,d5x0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d2x0,d3x0,d5x2,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d4x0,d6x0]
        ·rcases splitMultiple53 hwke (by decide) (2224) with d5x0|d5x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d4x0,d5x0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
          ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d1x1,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d4x0,d8x2]
           ·rcases splitMultiple53 hkpe (by decide) (429) with d8x0|d8x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d7x0,d8x0]
            ·rcases splitMultiple53 hgap (by decide) (344) with d9x0|d9x0
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d1x1,d8x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d7x0,d10x2]
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d9x0,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·exfalso;linarith only[high.eq,g0x0,wax0,d9x0,d10x0,d11x0]
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·rcases h.uCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4⟩
                  ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d11x0,d13x0,d14x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d11x0,d14x2]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d13x0,d14x0]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d15x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·exfalso;linarith only[g0x0,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d17x0,d18x0]
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d19x0,d20x0]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·rcases h.uCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4⟩
                           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d21x0,d22x0,d23x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d21x0,d23x2]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,g0x0,wax0,wax1,d18x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d25x0,d26x0]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·exfalso;linarith only[high.eq,g0x0,wax0,d26x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hgap (by decide) (355) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d28x0,d29x0]
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d29x0]
                   ·rcases h.uCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4⟩
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d14x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d13x0,d16x2]
    ·rcases step53 p (6773) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,av,ie,lm,g0x0,wax0,wax1,d0x0,d0x2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d2x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exfalso;linarith only[d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x1,d2x2,d2x3]
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases splitMultiple53 hkpe (by decide) (582) with d5x0|d5x0
         ·rcases step53 p (2770) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0,d6x0]
          ·rcases step53 k (1768) with d7x0|d7x0
           ·rcases splitMultiple53 hkpe (by decide) (580) with d8x0|d8x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (274) with d9x0|d9x0
             ·rcases splitMultiple53 hgap (by decide) (189) with d10x0|d10x0
              ·exfalso;linarith only[h.q.hi,ay,hmin,wax0,d0x1,d1x0,d7x0,d9x0,d10x0]
              ·rcases step53 p (2848) with d11x0|d11x0
               ·rcases splitMultiple53 hwke (by decide) (2370) with d12x0|d12x0
                ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d10x0,d11x0,d12x0]
                ·exfalso;linarith only[high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d7x0,d10x0,d11x0,d12x0]
               ·rcases step53 a (546) with d12x0|d12x0
                ·rcases splitMultiple53 htri (by decide) (454) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (190) with d14x0|d14x0
                  ·exfalso;linarith only[h.q.hi,hmin,hg,high.eq,d0x1,d1x0,d13x0,d14x0]
                  ·rcases step53 p (2874) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2369) with d16x0|d16x0
                    ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d14x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgre (by decide) (-452) with d17x0|d17x0
                     ·exfalso;linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d7x0,d14x0,d17x0]
                     ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d15x0,d16x0,d17x0]
                   ·rcases splitMultiple53 htri (by decide) (451) with d16x0|d16x0
                    ·rcases splitMultiple53 hrp (by decide) (-192) with d17x0|d17x0
                     ·rcases step53 p (2900) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2368) with d19x0|d19x0
                       ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d17x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hgre (by decide) (-449) with d20x0|d20x0
                        ·exfalso;linarith only[high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d7x0,d17x0,d18x0,d20x0]
                        ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d18x0,d19x0,d20x0]
                      ·rcases step53 k (1766) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (575) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d20x0]
                        ·exfalso;linarith only[hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hwke (by decide) (2368) with d20x0|d20x0
                        ·rcases splitMultiple53 h4 (by decide) (768) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hg,high.eq,wax1,d0x0,d1x0,d2x3,d3x0,d17x0,d19x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d20x0,d21x0]
                        ·rcases splitGap53 h.q.hp (by decide) (832) with d21x0|d21x0
                         ·rcases splitMultiple53 h4 (by decide) (768) with d22x0|d22x0
                          ·exfalso;linarith only[d20x0,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d7x0,d20x0,d22x0]
                         ·exfalso;linarith only[high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d7x0,d17x0,d21x0]
                     ·exfalso;linarith only[h.q.hi,hmin,hg,d0x1,d1x0,d16x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (128) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d15x0,d16x0,d17x0]
                     ·exfalso;linarith only[ie,high.w5,g0x0,wax0,d0x1,d4x0,d7x0,d16x0,d17x0]
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d12x0,d13x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d7x0,d11x0,d12x0]
             ·rcases step53 p (2822) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d10x0]
              ·rcases step53 k (1767) with d11x0|d11x0
               ·exfalso;linarith only[ya,hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d9x0,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d8x0,d11x0,d12x0]
                ·exfalso;linarith only[ya,ie,high.eq,high.w5,g0x0,wax0,d0x1,d4x0,d7x0,d9x0,d12x0]
            ·exfalso;linarith only[hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d7x0,d8x0]
           ·rcases splitMultiple53 hwke (by decide) (2373) with d8x0|d8x0
            ·rcases splitMultiple53 h4 (by decide) (768) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,hg,high.eq,wax1,d0x0,d1x0,d2x3,d3x0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgre (by decide) (-455) with d10x0|d10x0
              ·exfalso;linarith only[hg,high.eq,wax0,d8x0,d9x0,d10x0]
              ·rcases splitMultiple53 hkpe (by decide) (579) with d11x0|d11x0
               ·rcases splitMultiple53 htri (by decide) (453) with d12x0|d12x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (271) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (191) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,hg,high.eq,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d9x0,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 htri (by decide) (450) with d15x0|d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (128) with d16x0|d16x0
                    ·exfalso;linarith only[wax0,d9x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d16x0]
                   ·rcases splitMultiple53 hkpe (by decide) (578) with d16x0|d16x0
                    ·exfalso;linarith only[high.eq,g0x0,wax0,d8x0,d14x0,d15x0,d16x0]
                    ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d8x0,d14x0,d16x0]
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·exfalso;linarith only[wax0,d9x0,d14x0]
                  ·exfalso;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,wax0,d4x0,d8x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d9x0,d11x0,d12x0]
               ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d8x0,d10x0,d11x0]
            ·rcases splitMultiple53 hrp (by decide) (-188) with d9x0|d9x0
             ·rcases splitMultiple53 hkpe (by decide) (581) with d10x0|d10x0
              ·rcases splitMultiple53 htri (by decide) (459) with d11x0|d11x0
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exfalso;linarith only[h.q.hi,g0x0,wax0,d0x1,d1x0,d8x0,d11x0,d12x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d10x0,d12x0]
               ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d10x0,d11x0]
              ·rcases splitMultiple53 htri (by decide) (462) with d11x0|d11x0
               ·rcases splitGap53 h.q.hp (by decide) (837) with d12x0|d12x0
                ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d10x0,d11x0,d12x0]
                ·rcases step53 p (2840) with d13x0|d13x0
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·exfalso;linarith only[g0x0,d9x0,d12x0,d14x0]
                  ·exfalso;linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d4x0,d5x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·exfalso;linarith only[g0x0,d9x0,d12x0,d14x0]
                  ·rcases step53 p (2910) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0,d14x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d10x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0,d16x0]
               ·exfalso;linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d5x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0,d8x0,d9x0]
         ·rcases splitMultiple53 hgre (by decide) (-465) with d6x0|d6x0
          ·rcases splitMultiple53 hkpe (by decide) (583) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d6x0,d7x0]
           ·rcases splitMultiple53 htri (by decide) (466) with d8x0|d8x0
            ·rcases splitMultiple53 hgap (by decide) (187) with d9x0|d9x0
             ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 hwke (by decide) (2384) with d10x0|d10x0
              ·exfalso;linarith only[high.eq,g0x0,wax0,d6x0,d9x0,d10x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (279) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d6x0,d10x0,d11x0]
               ·exfalso;linarith only[h.q.he.2,ya,high.eq,high.w5,d4x0,d8x0,d11x0]
            ·rcases splitMultiple53 hkpe (by decide) (584) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgap (by decide) (187) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d4x0,d9x0,d10x0]
              ·rcases splitMultiple53 hkpe (by decide) (585) with d11x0|d11x0
               ·exfalso;linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d8x0,d10x0,d11x0]
               ·rcases splitMultiple53 hgre (by decide) (-467) with d12x0|d12x0
                ·rcases splitMultiple53 hwke (by decide) (2389) with d13x0|d13x0
                 ·exfalso;linarith only[high.eq,g0x0,wax0,d10x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (586) with d14x0|d14x0
                  ·exfalso;linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d4x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hrp (by decide) (-190) with d16x0|d16x0
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (282) with d17x0|d17x0
                     ·rcases splitMultiple53 hgre (by decide) (-470) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d15x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgap (by decide) (190) with d19x0|d19x0
                       ·exfalso;linarith only[hg,high.eq,d15x0,d18x0,d19x0]
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (280) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d12x0,d15x0,d20x0]
                        ·rcases step53 p (2842) with d21x0|d21x0
                         ·rcases splitMultiple53 hwke (by decide) (2409) with d22x0|d22x0
                          ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d19x0,d21x0,d22x0]
                          ·rcases splitMultiple53 htri (by decide) (468) with d23x0|d23x0
                           ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d21x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hwke (by decide) (2411) with d24x0|d24x0
                            ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,wax0,d19x0,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (130) with d25x0|d25x0
                             ·exfalso;linarith only[high.eq,g0x0,wax0,d19x0,d24x0,d25x0]
                             ·exfalso;linarith only[h.q.he.2,ay,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d17x0,d21x0,d25x0]
                         ·rcases splitMultiple53 h.hd (by decide) (130) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d12x0,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d18x0,d22x0]
                     ·rcases splitMultiple53 hwke (by decide) (2410) with d18x0|d18x0
                      ·exfalso;linarith only[h.q.he.2,ya,high.eq,high.w5,g0x0,wax0,d4x0,d16x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgre (by decide) (-471) with d19x0|d19x0
                       ·rcases splitMultiple53 hwke (by decide) (2412) with d20x0|d20x0
                        ·exfalso;linarith only[high.eq,g0x0,wax0,d16x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (130) with d21x0|d21x0
                         ·exfalso;linarith only[g0x0,wax0,d16x0,d20x0,d21x0]
                         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (285) with d22x0|d22x0
                          ·rcases splitMultiple53 hgre (by decide) (-475) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d21x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (595) with d24x0|d24x0
                            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (283) with d25x0|d25x0
                             ·rcases splitMultiple53 hgap (by decide) (192) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d21x0,d25x0,d26x0]
                              ·exfalso;linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d19x0,d24x0,d26x0]
                             ·rcases step53 p (2852) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d21x0,d24x0,d26x0]
                              ·rcases step53 k (1809) with d27x0|d27x0
                               ·exfalso;linarith only[ya,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d21x0,d25x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (131) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d24x0,d27x0,d28x0]
                                ·exfalso;linarith only[h.q.he.1,ya,ie,high.eq,high.w5,g0x0,wax0,d0x1,d24x0,d25x0,d28x0]
                            ·rcases splitMultiple53 hrp (by decide) (-192) with d25x0|d25x0
                             ·rcases splitMultiple53 htri (by decide) (474) with d26x0|d26x0
                              ·rcases splitGap53 h.q.hp (by decide) (857) with d27x0|d27x0
                               ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d24x0,d26x0,d27x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d26x0,d27x0]
                              ·rcases splitMultiple53 hkpe (by decide) (596) with d27x0|d27x0
                               ·exfalso;linarith only[high.eq,g0x0,wax0,d23x0,d25x0,d26x0,d27x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d23x0,d27x0]
                             ·exfalso;linarith only[hg,high.eq,d21x0,d23x0,d25x0]
                          ·rcases splitMultiple53 h.hd (by decide) (131) with d23x0|d23x0
                           ·rcases splitMultiple53 hgre (by decide) (-476) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d23x0,d24x0]
                            ·exfalso;linarith only[h.q.he.2,ya,high.eq,high.w5,d4x0,d22x0,d24x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d23x0]
                       ·exfalso;linarith only[h.q.he.2,ya,high.eq,high.w5,d4x0,d17x0,d19x0]
                    ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d3x0,d4x0,d15x0,d16x0]
                ·rcases splitMultiple53 hgap (by decide) (188) with d13x0|d13x0
                 ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d11x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hwke (by decide) (2393) with d14x0|d14x0
                  ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,wax0,d8x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·exfalso;linarith only[high.eq,g0x0,wax0,d12x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hkpe (by decide) (589) with d16x0|d16x0
                    ·exfalso;linarith only[high.eq,g0x0,wax0,d8x0,d12x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgap (by decide) (191) with d17x0|d17x0
                     ·exfalso;linarith only[hg,high.eq,d12x0,d15x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (590) with d18x0|d18x0
                      ·exfalso;linarith only[high.eq,g0x0,wax0,d8x0,d12x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgap (by decide) (192) with d19x0|d19x0
                       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d12x0,d18x0,d19x0]
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d19x0]
          ·rcases splitGap53 h.q.hp (by decide) (838) with d7x0|d7x0
           ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d5x0,d6x0,d7x0]
           ·rcases splitMultiple53 hgap (by decide) (187) with d8x0|d8x0
            ·exfalso;linarith only[d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 hwke (by decide) (2379) with d9x0|d9x0
             ·exfalso;linarith only[high.eq,g0x0,wax0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 hkpe (by decide) (583) with d10x0|d10x0
              ·rcases step53 p (2814) with d11x0|d11x0
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exfalso;linarith only[high.eq,g0x0,wax0,d8x0,d9x0,d12x0]
                ·exfalso;linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d4x0,d10x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exfalso;linarith only[high.eq,g0x0,wax0,d8x0,d9x0,d12x0]
                ·rcases step53 p (2884) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d10x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d5x0,d13x0,d14x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d10x0,d14x0]
              ·rcases step53 p (2788) with d11x0|d11x0
               ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d6x0,d8x0,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exfalso;linarith only[high.eq,g0x0,wax0,d8x0,d9x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (189) with d13x0|d13x0
                 ·exfalso;linarith only[hg,high.eq,d6x0,d12x0,d13x0]
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (277) with d14x0|d14x0
                  ·rcases splitMultiple53 hgap (by decide) (190) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d12x0,d14x0,d15x0]
                   ·rcases step53 p (2858) with d16x0|d16x0
                    ·rcases splitMultiple53 hwke (by decide) (2389) with d17x0|d17x0
                     ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hgre (by decide) (-460) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2391) with d19x0|d19x0
                       ·exfalso;linarith only[high.eq,g0x0,wax0,d15x0,d18x0,d19x0]
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (276) with d20x0|d20x0
                        ·exfalso;linarith only[ay,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d16x0,d18x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (129) with d21x0|d21x0
                         ·exfalso;linarith only[high.eq,g0x0,wax0,d15x0,d19x0,d21x0]
                         ·exfalso;linarith only[h.q.he.2,ay,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d14x0,d16x0,d21x0]
                      ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d16x0,d17x0,d18x0]
                    ·rcases splitMultiple53 h.hd (by decide) (129) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d10x0,d16x0,d17x0]
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d14x0,d17x0]
                  ·rcases step53 p (2832) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2390) with d16x0|d16x0
                    ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d13x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgre (by decide) (-463) with d17x0|d17x0
                     ·rcases splitMultiple53 hwke (by decide) (2392) with d18x0|d18x0
                      ·exfalso;linarith only[high.eq,g0x0,wax0,d13x0,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (129) with d19x0|d19x0
                       ·exfalso;linarith only[high.eq,g0x0,wax0,d13x0,d18x0,d19x0]
                       ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d6x0,d15x0,d19x0]
                     ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d15x0,d16x0,d17x0]
                   ·rcases step53 k (1781) with d16x0|d16x0
                    ·exfalso;linarith only[ya,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d12x0,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (129) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d13x0,d16x0,d17x0]
                     ·rcases step53 p (2868) with d18x0|d18x0
                      ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d6x0,d17x0,d18x0]
                      ·rcases step53 a (558) with d19x0|d19x0
                       ·rcases splitMultiple53 htri (by decide) (464) with d20x0|d20x0
                        ·rcases splitMultiple53 hgap (by decide) (192) with d21x0|d21x0
                         ·exfalso;linarith only[h.q.hi,hg,high.eq,d0x1,d1x0,d17x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d14x0,d21x0]
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d17x0,d19x0,d20x0]
                       ·exfalso;linarith only[h.q.he.2,high.eq,high.w5,d4x0,d6x0,d19x0]
        ·exfalso;linarith only[h.q.he.2,d0x1,d1x0,d4x0]
       ·exfalso;linarith only[h.q.he.2,h.bi,d0x1,d1x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,wax0,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,hmin,ie,high.eq,high.w5,g0x0,wax0,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,hmin,ie,lm,high.eq,high.w2,g0x0,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,ie,la,high.eq,g0x0,g0x1,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,ie,la,high.eq,g0x0,g0x1,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,g0x1,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,g0x1,d0x0,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,hmin,high.eq,high.w5,g0x0,g0x1,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,ie,la,high.eq,g0x0,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,g0x0,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,cm,hmin,ie,lm,high.eq,high.w2,g0x0,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,ie,la,high.eq,high.w2,g0x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x474taltr5

section ProofsLocalPay72PriceProofG25663x398taltr7
set_option linter.all false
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ue,ezr,kwz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,hmin,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,hmin,ezr,erz,az,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,hmin,ezr,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d2x0]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,z0x0,z0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,z0x0,z0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,hz.hw,z0x0,z0x1,d1x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,hmin,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,hmin,ezr,erz,az,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.pay.pos,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,hmin,ezr,erz,z0x0,z0x1,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,av,hmin,ezr,erz,az,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,hmin,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·by_cases tt:0<T
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,ut,uk,hmin,hg,z0x1,d0x0,(h.pay.fixed67 tt)]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,uk,hmin,hg,lf,z0x1,d0x0,(le_of_not_gt tt)]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,hX,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,hk,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,re,ut,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,re,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases splitGap53 h.modT (by decide) (1) with d3x0|d3x0
       ·rcases step53 r (1) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,um,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x2,d2x4,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0,d2x2,d4x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
    ·have vr:=hv d0x0
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,uk,ur,ue,cm,hmin,hk,lmu,xmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hgre (by decide) (-101) with d0x0|d0x0
    ·rcases splitMultiple53 hkpe (by decide) (334) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitMultiple53 hgap (by decide) (309) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (335) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,ie,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 hgre (by decide) (-102) with d4x0|d4x0
        ·rcases splitMultiple53 hwke (by decide) (2023) with d5x0|d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,d4x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d2x0,d6x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d2x0,d6x1,d6x2]
         ·rcases step53 G (2076) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d5x0,d6x0]
          ·rcases splitMultiple53 hwke (by decide) (2024) with d7x0|d7x0
           ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d6x0,d7x0]
           ·rcases splitGap53 h.q.hp (by decide) (726) with d8x0|d8x0
            ·exfalso;linarith only[hg,high.eq,wax0,d4x0,d7x0,d8x0]
            ·rcases splitMultiple53 hgap (by decide) (312) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d8x0,d9x0]
             ·rcases splitMultiple53 hgre (by decide) (-103) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d10x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d9x0,d10x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d3x0,d4x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,wax2,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.modT (by decide) (686) with d2x0|d2x0
      ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x0]
      ·rcases splitMultiple53 h4 (by decide) (768) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x0,d3x0]
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0]
        ·rcases splitMultiple53 hwke (by decide) (2224) with d5x0|d5x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d4x0,d5x0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
          ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d6x0,d7x0]
           ·rcases splitMultiple53 hkpe (by decide) (429) with d8x0|d8x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d7x0,d8x0]
            ·rcases splitMultiple53 hgap (by decide) (344) with d9x0|d9x0
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d8x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d7x0,d10x2]
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d9x0,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·exfalso;linarith only[high.eq,g0x0,wax0,d9x0,d10x0,d11x0]
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d11x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d13x0,d14x0]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d15x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·exfalso;linarith only[g0x0,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d17x0,d18x0]
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d19x0,d20x0]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d21x0,d22x0]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d18x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d25x0,d26x0]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·exfalso;linarith only[high.eq,g0x0,wax0,d26x0,d27x0,d28x0]
                                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d28x0]
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d14x0,d15x0]
    ·rcases step53 p (6773) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d2x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d2x1]
    ·rcases splitMultiple53 hrp (by decide) (-684) with d2x0|d2x0
     ·rcases splitMultiple53 hkpe (by decide) (726) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d1x1,d2x0,d3x0]
      ·rcases splitMultiple53 hgap (by decide) (684) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d3x0,d4x0]
       ·rcases splitMultiple53 hkpe (by decide) (727) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d4x0,d5x0]
        ·rcases splitMultiple53 hgap (by decide) (685) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d5x0,d6x0]
         ·rcases splitMultiple53 hkpe (by decide) (728) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d6x0,d7x0]
          ·rcases splitMultiple53 hgap (by decide) (686) with d8x0|d8x0
           ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d7x0,d8x0]
           ·rcases splitMultiple53 hkpe (by decide) (729) with d9x0|d9x0
            ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d8x0,d9x0]
            ·rcases splitMultiple53 hgap (by decide) (687) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d9x0,d10x0]
             ·rcases splitMultiple53 hkpe (by decide) (730) with d11x0|d11x0
              ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d10x0,d11x0]
              ·rcases splitMultiple53 hrp (by decide) (-689) with d12x0|d12x0
               ·rcases splitMultiple53 hkpe (by decide) (731) with d13x0|d13x0
                ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d1x1,d12x0,d13x0]
                ·rcases splitGap53 h.q.hp (by decide) (1376) with d14x0|d14x0
                 ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d1x0,d1x2,d1x3,d12x0,d13x0,d14x0]
                 ·rcases splitMultiple53 hgap (by decide) (689) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d1x3,d14x0,d15x0]
                  ·rcases splitMultiple53 hwke (by decide) (4221) with d16x0|d16x0
                   ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d15x0,d16x0]
                   ·rcases step53 G (4136) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,ya,high.eq,g0x0,g0x1,y,d1x0,d1x2,d1x3,d15x0,d16x0,d17x0]
                    ·rcases splitMultiple53 hwke (by decide) (4222) with d18x0|d18x0
                     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d17x0,d18x0]
                     ·rcases splitGap53 h.q.hp (by decide) (1378) with d19x0|d19x0
                      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d17x0,d19x0]
                      ·rcases splitMultiple53 hgap (by decide) (690) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d1x3,d19x0,d20x0]
                       ·rcases splitMultiple53 hwke (by decide) (4227) with d21x0|d21x0
                        ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d20x0,d21x0]
                        ·rcases step53 k (2933) with d22x0|d22x0
                         ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d21x0,d22x0]
                         ·rcases splitGap53 h.q.hp (by decide) (1380) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,d1x0,d1x3,d22x0,d23x0]
                          ·rcases splitMultiple53 hgap (by decide) (691) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3,d23x0,d24x0]
                           ·rcases step53 k (2937) with d25x0|d25x0
                            ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d0x0,d1x1,d24x0,d25x0]
                            ·rcases splitMultiple53 hwke (by decide) (4234) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d1x0,d1x3,d24x0,d25x0,d26x0]
                             ·rcases splitGap53 h.q.hp (by decide) (1382) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,d1x0,d1x3,d26x0,d27x0]
                              ·rcases splitMultiple53 hgap (by decide) (692) with d28x0|d28x0
                               ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3,d27x0,d28x0]
                               ·rcases step53 p (3408) with d29x0|d29x0
                                ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,d0x0,d1x1,d1x3,d28x0,d29x0]
                                ·rcases splitMultiple53 hwke (by decide) (4240) with d30x0|d30x0
                                 ·rcases splitMultiple53 hb0 (by omega) (11) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (129) with d32x0|d32x0
                                   ·exfalso;linarith only[high.eq,g0x0,d26x0,d28x0,d31x0,d32x0]
                                   ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d30x0,d32x0]
                                  ·exfalso;linarith only[hmin,d27x0,d30x0,d31x0]
                                 ·rcases splitGap53 h.q.hp (by decide) (1384) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,d1x0,d1x3,d30x0,d31x0]
                                  ·rcases splitMultiple53 hgap (by decide) (693) with d32x0|d32x0
                                   ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d29x0,d31x0,d32x0]
                                   ·rcases step53 p (3413) with d33x0|d33x0
                                    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,d0x0,d1x1,d1x3,d32x0,d33x0]
                                    ·rcases splitMultiple53 hwke (by decide) (4246) with d34x0|d34x0
                                     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,d1x0,d32x0,d33x0,d34x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (130) with d35x0|d35x0
                                      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d1x0,d1x1,d1x3,d32x0,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d35x0]
               ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3,d11x0,d12x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d1x3,d2x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hmin,lm,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x398taltr7

section ProofsLocalPay71PriceProofG25663x354
set_option linter.all false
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,z0x0,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x2,d1x3,d2x0]
     ·rcases step53 p (351) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,hz.hw,z0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,ez,erz,az,z0x0,z0x1,d1x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,ut,ez,erz,az,z0x0,z0x1,d1x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,z0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,z0x1,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ez,ezr,erz,az,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ez,ezr,erz,az,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases step53 p (10189) with d2x0|d2x0
     ·rcases step53 w (-2566) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,ie,d2x0,d3x0]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,ie,z0x1,d0x0,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,hg,ie,z0x1,d0x0,d1x0,d4x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 w (-2566) with d4x0|d4x0
       ·rcases step53 r (511) with d5x0|d5x0
        ·rcases step53 p (10193) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.hK,uk,lf,d0x0,d4x0,d5x0,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,ie,lf,z0x1,d0x0,d3x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hg,ie,lf,z0x1,d0x0,d1x0,d4x0,d7x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,z0x1,d0x0,d3x0,d5x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,ie,z0x1,d0x0,d2x0,d3x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,hg,ie,z0x1,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,uk,hg,ie,lf,z0x1,d0x0,d1x0,d5x0,d5x1,d5x5]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,z0x1,d0x0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,z0x1,d0x0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,z0x1,d0x0,d1x0,d3x0,d3x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d1x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,av,uk,cm,hg,ie,z0x1,d0x2,d1x0]
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d1x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hs,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,hs,rv,g0x0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,hs,hX,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,ur,cm,ie,hk,hs,rv,xmu,g0x0,y,d0x0]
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax2]
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,d1x1,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (102) with d0x0|d0x0
    ·rcases step53 k (153) with d1x0|d1x0
     ·rcases step53 r (204) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax2,wax3,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax2,wax3,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax2,wax3,d1x1,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,wax2,d1x1,d1x2]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.modT (by decide) (215) with d4x0|d4x0
         ·rcases step53 w (341) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,av,hg,ie,high.eq,wax0,y7,d1x1,d3x0,d4x0,d5x0]
          ·rcases step53 e (0) with d6x0|d6x0
           ·rcases step53 T (853) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,y7,d1x1,d3x0,d5x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d3x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x0,d3x0,d4x0,d6x0]
         ·rcases step53 a (0) with d5x0|d5x0
          ·rcases step53 r (170) with d6x0|d6x0
           ·exfalso;linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,d2x0,d6x0]
           ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,un,av,ie,high.eq,g0x0,wax0,y7,d1x1,d4x0,d5x0,d6x0]
          ·rcases splitGap53 h.modT (by decide) (216) with d6x0|d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d3x0,d4x0,d5x0,d7x0]
            ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
             ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,y7,d1x1,d2x0,d3x0,d6x0,d7x0,d8x0]
             ·exfalso;linarith only[un,d4x0,d8x4]
           ·rcases step53 k (276) with d7x0|d7x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0]
            ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
             ·rcases step53 p (789) with d9x0|d9x0
              ·rcases step53 T (868) with d10x0|d10x0
               ·rcases step53 a (1) with d11x0|d11x0
                ·exfalso;linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,g0x0,eq7,d1x1,d7x0,d9x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,hg,ie,high.eq,eq7,y7,d1x1,d3x0,d6x0,d7x0,d8x0,d11x0]
               ·rcases splitGap53 h.modT (by decide) (217) with d11x0|d11x0
                ·exfalso;linarith only[d3x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,hg,ie,high.eq,eq7,y7,d3x0,d5x0,d7x0,d11x0]
              ·rcases step53 e (0) with d10x0|d10x0
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d3x0,d5x0,d6x0,d10x0]
               ·rcases step53 b (0) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,high.eq,g0x0,eq7,y7,d1x1,d2x0,d3x0,d6x0,d7x0,d8x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,g0x0,eq7,y7,d1x1,d2x0,d3x0,d5x0,d7x0,d8x0,d9x0,d10x0,d11x0]
             ·exfalso;linarith only[un,d6x0,d8x4]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x2,d4x0]
         ·rcases splitGap53 h.modT (by decide) (213) with d5x0|d5x0
          ·rcases step53 p (817) with d6x0|d6x0
           ·rcases step53 k (277) with d7x0|d7x0
            ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d3x0,d5x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,eq7,y7,d1x1,d3x0,d5x0,d6x0,d7x0]
           ·rcases step53 k (277) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,y7,d1x1,d4x0,d5x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,eq7,y7,d1x1,d3x0,d3x2,d5x0,d7x0]
          ·rcases step53 a (3) with d6x0|d6x0
           ·rcases step53 k (277) with d7x0|d7x0
            ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d4x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,g0x0,eq7,y7,d1x1,d3x0,d3x2,d7x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exfalso;linarith only[ay,d6x0,d7x0]
            ·rcases step53 r (172) with d8x0|d8x0
             ·exfalso;linarith only[h.q.hv.1,hg,ie,lm,d4x0,d6x0,d8x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d1x1,d8x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x2]
   ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,ie,lm,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x354
