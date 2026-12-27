import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem BillPJoin73h256z148 {P:ℤ} (hp0:256≤P):Rules53 .p P ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.bi,h.so,ez,ezr,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,ez,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.bi,h.so,re,un,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.bi,h.so,h.limit,av,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hs,h.bi,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.bi,h.so,ez,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[un,d1x0,d3x4]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.bi,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d2x0,d3x0,d4x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.bi,h.so,ut,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ezr,z0x0,z0x1,z0x2,z0x3,d0x1,d2x1,ve,vr]
   ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,ut,av,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.bi,h.so,ez,ezr,z0x0,z0x1,z0x2,z0x4,d0x0,d1x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,ez,ezr,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.bi,h.so,re,un,ezr,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.bi,h.so,h.limit,av,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hs,h.bi,ez,ezr,erz,z0x0,z0x1,z0x2,z0x4,d1x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.bi,h.so,ez,ezr,z0x0,z0x1,z0x2,z0x4,d1x0,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[un,d1x0,d3x4]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x4,d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.bi,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x0,d0x1,d2x0,d3x0,d4x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.bi,h.so,ut,z0x0,z0x1,z0x2,z0x4,d0x0,d1x0,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x0,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ezr,z0x0,z0x1,z0x2,z0x4,d0x1,d2x1,ve,vr]
   ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,ut,av,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,re,hmin,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hs,h.bi,h.limit,re,ut,av,hmin,ez,erz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.limit,re,ut,av,hmin,ez,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.bi,h.so,h.pay.pole.1,uv,hmin,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.bi,h.so,h.pay.pole.1,uv,hmin,ez,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.bi,h.so,ut,uv,hmin,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pole.1,uv,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,cm,hmin,ie,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,h.pay.pole.1,uv,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.ha,h.bi,h.so,ut,av,cm,hmin,ie,her,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·rcases step53 r (257) with d2x0|d2x0
     ·linarith only[hmin,hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
      ·linarith only[h.q.he.2,d2x0,d3x0]
      ·rcases step53 k (130) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.so,ut,av,ie,her,z0x1,z0x2,d0x0,d1x0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (129) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d4x0,d5x0]
        ·rcases step53 k (131) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d5x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (130) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d6x0,d7x0]
          ·rcases step53 k (132) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d7x0,d8x0]
           ·rcases splitGap53 h.q.hp (by decide) (131) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d8x0,d9x0]
            ·rcases step53 k (133) with d10x0|d10x0
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d9x0,d10x0]
             ·rcases splitGap53 h.q.hp (by decide) (132) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d10x0,d11x0]
              ·rcases step53 k (134) with d12x0|d12x0
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d11x0,d12x0]
               ·rcases splitGap53 h.q.hp (by decide) (133) with d13x0|d13x0
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d12x0,d13x0]
                ·rcases step53 k (135) with d14x0|d14x0
                 ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d13x0,d14x0]
                 ·rcases splitGap53 h.q.hp (by decide) (134) with d15x0|d15x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d14x0,d15x0]
                  ·rcases step53 k (136) with d16x0|d16x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d15x0,d16x0]
                   ·rcases splitGap53 h.q.hp (by decide) (135) with d17x0|d17x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d16x0,d17x0]
                    ·rcases step53 k (137) with d18x0|d18x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d17x0,d18x0]
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,av,hg,ie,z0x0,z0x1,z0x2,d0x0,d1x0,d18x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,um,hmin,gr,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,hmin,hg,hs,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,h.pay.pole.1,uv,hmin,hg,hs,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,hmin,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,uv,hmin,hg,hs,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,hmin,hg,hs,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.pay.pole.1,re,av,cm,hmin,hs,lmu,xmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,um,cm,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d3x0]
       ·rcases step53 k (-1) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hs,re,ie,hk,d4x0]
        ·rcases step53 b (0) with d5x0|d5x0
         ·linarith only[h.bi,h.so,re,ut,cm,hk,g0x0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.he.2,h.q.hv.2,h.bi,re,ut,cm,hk,g0x0,wax1,wax2,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.he.2,h.bi,re,ut,uk,cm,ie,hk,g0x0,wax0,wax1,wax2,d1x0,d2x0]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,h.pay.pole.1,av,cm,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.he.2,vr,d3x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,av,cm,ie,hs,g0x0,wax1,wax2,d1x1,d2x0,d3x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.so,h.pay.pole.1,av,cm,hmin,hs,hX,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.so,h.limit,re,ut,av,cm,hmin,hs,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hs,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.pay.pole.1,um,hmin,hg,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hmin,hg,la,high.eq,wax0,d1x0]
     ·rcases step53 k (127) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,ut,av,hg,ie,high.eq,wax1,wax2,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
       ·linarith only[h.q.he.2,h.q.ha,hg,hw,high.eq,wax0,d2x0,d3x0]
       ·rcases step53 k (128) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pole.1,av,hg,ie,high.eq,wax1,wax2,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (129) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,d4x0,d5x0]
         ·rcases step53 k (129) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,ut,hg,ie,high.eq,wax1,wax2,d0x0,d5x0,d6x0]
          ·rcases splitGap53 h.q.hp (by decide) (130) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,hg,la,hw,high.eq,wax0,wax1,wax2,d0x0,d6x0,d7x0]
           ·rcases step53 k (130) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,ut,hg,ie,high.eq,wax1,wax2,d0x0,d7x0,d8x0]
            ·rcases splitGap53 h.q.hp (by decide) (131) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,hg,la,hw,high.eq,wax0,wax1,wax2,d0x0,d8x0,d9x0]
             ·rcases step53 k (131) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,ut,hg,ie,high.eq,wax1,wax2,d0x0,d9x0,d10x0]
              ·rcases splitGap53 h.q.hp (by decide) (132) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,hg,la,hw,high.eq,wax0,wax1,wax2,d0x0,d10x0,d11x0]
               ·rcases step53 k (132) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,ut,hg,ie,high.eq,wax1,wax2,d0x0,d11x0,d12x0]
                ·rcases splitGap53 h.q.hp (by decide) (133) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,hg,la,hw,high.eq,wax0,wax1,wax2,d0x0,d12x0,d13x0]
                 ·rcases step53 k (133) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,ut,hg,ie,high.eq,wax1,wax2,d0x0,d13x0,d14x0]
                  ·rcases splitGap53 h.q.hp (by decide) (134) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,hg,la,hw,high.eq,wax0,wax1,wax2,d0x0,d14x0,d15x0]
                   ·rcases step53 k (134) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,ut,hg,ie,high.eq,wax1,wax2,d0x0,d15x0,d16x0]
                    ·rcases splitGap53 h.q.hp (by decide) (135) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,hg,la,hw,high.eq,wax0,wax1,wax2,d0x0,d16x0,d17x0]
                     ·rcases step53 k (135) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,ut,hg,ie,high.eq,wax1,wax2,d0x0,d17x0,d18x0]
                      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x0,d18x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,av,hmin,hg,ie,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,hmin,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (179) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.so,ut,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
      ·linarith only[h.q.he.2,d1x0,d2x0]
      ·rcases step53 w (336) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,ut,hg,ie,la,high.eq,wax1,wax2,d0x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,ut,av,hmin,hg,high.eq,wax0,wax1,wax2,d4x1,d4x3]
       ·rcases step53 k (167) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.so,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (90) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,d3x0,d4x0,d5x0]
         ·rcases step53 w (340) with d6x0|d6x0
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,ut,ie,la,high.eq,wax0,wax1,wax2,d0x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d5x0,d7x0,d7x1]
          ·rcases step53 k (169) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,d6x0,d7x0]
           ·rcases splitGap53 h.q.hp (by decide) (91) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,d8x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,av,hmin,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,ut,uv,cm,hmin,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.bi,av,cm,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
      ·linarith only[d0x0,d1x4]
     ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,av,cm,hmin,high.eq,high.w2,wax0,wax1,d0x1,d1x0]
      ·rcases step53 p (2088) with d2x0|d2x0
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,ut,cm,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x0,d2x0]
       ·rcases step53 k (277) with d3x0|d3x0
        ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,ut,cm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d1x0,d3x0]
        ·rcases step53 p (2090) with d4x0|d4x0
         ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,ut,av,cm,ie,high.eq,g0x0,wax0,wax1,d0x2,d0x3,d3x0,d4x0]
         ·rcases step53 w (343) with d5x0|d5x0
          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,ut,cm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d3x0,d5x0]
          ·rcases step53 r (171) with d6x0|d6x0
           ·linarith only[h.q.hv.1,h.q.ha,ie,d0x2,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (85) with d7x0|d7x0
            ·linarith only[h.q.he.2,d6x0,d7x0]
            ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,ut,cm,ie,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d7x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,ut,cm,hmin,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pole.1,av,cm,hmin,high.eq,high.w2,g0x0,wax0,wax1,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,ut,cm,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,ut,cm,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,ut,uv,cm,hmin,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,ut,av,hmin,lm,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (255) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,av,hmin,lm,la,g0x0,g0x1,y,d0x0,d0x1,d0x2,d4x0]
       ·rcases step53 k (512) with d5x0|d5x0
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,ut,cm,la,high.eq,y,d0x0,d0x1,d0x2,d1x0,d2x1,d3x0,d4x0,d5x0]
        ·rcases step53 r (513) with d6x0|d6x0
         ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,cm,ie,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d3x0,d5x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (256) with d7x0|d7x0
          ·linarith only[h.q.he.2,d6x0,d7x0]
          ·rcases step53 k (514) with d8x0|d8x0
           ·linarith only[h.q.he.2,h.bi,ut,cm,ie,la,high.eq,y,d0x0,d0x1,d0x2,d1x0,d2x1,d2x2,d7x0,d8x0]
           ·rcases step53 r (515) with d9x0|d9x0
            ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,cm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d3x0,d8x0,d9x0]
            ·rcases splitGap53 h.q.hp (by decide) (257) with d10x0|d10x0
             ·linarith only[h.q.he.2,d9x0,d10x0]
             ·rcases step53 k (516) with d11x0|d11x0
              ·linarith only[h.q.he.2,h.bi,ut,cm,ie,la,high.eq,y,d0x0,d0x1,d0x2,d1x0,d2x1,d2x2,d10x0,d11x0]
              ·rcases step53 r (517) with d12x0|d12x0
               ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,cm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d3x0,d11x0,d12x0]
               ·rcases splitGap53 h.q.hp (by decide) (258) with d13x0|d13x0
                ·linarith only[h.q.he.2,d12x0,d13x0]
                ·rcases step53 k (518) with d14x0|d14x0
                 ·linarith only[h.q.he.2,h.bi,ut,cm,ie,la,high.eq,y,d0x0,d0x1,d0x2,d1x0,d2x1,d2x2,d13x0,d14x0]
                 ·rcases step53 r (519) with d15x0|d15x0
                  ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,cm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d3x0,d14x0,d15x0]
                  ·rcases splitGap53 h.q.hp (by decide) (259) with d16x0|d16x0
                   ·linarith only[h.q.he.2,d15x0,d16x0]
                   ·rcases step53 k (520) with d17x0|d17x0
                    ·linarith only[h.q.he.2,h.bi,ut,cm,ie,la,high.eq,y,d0x0,d0x1,d0x2,d1x0,d2x1,d2x2,d16x0,d17x0]
                    ·rcases step53 r (521) with d18x0|d18x0
                     ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,cm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d3x0,d17x0,d18x0]
                     ·linarith only[h.q.hv.2,h.bi,ut,cm,ie,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x2,d3x0,d18x0]
      ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,cm,hmin,ie,high.eq,high.w2,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x2,d3x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,hmin,lm,la,high.eq,g0x0,g0x1,y,d0x1,d0x2,d1x0,d2x1,d3x0]
      ·linarith only[h.q.he.2,h.bi,h.so,ut,av,hmin,high.eq,high.w2,g0x1,y,d0x0,d0x1,d0x2,d2x2,d3x1,d3x3]
     ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,ut,cm,hmin,ie,lm,high.eq,y,d0x0,d0x1,d0x2,d1x0,d2x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,av,hmin,ie,lm,high.eq,g0x1,y,d0x0,d0x1,d0x2,d2x1]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,av,hmin,high.eq,high.w2,high.w5,g0x1,y,d0x0,d0x1,d0x2,d1x1,d1x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,av,hmin,lm,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,cm,hmin,la,high.eq,high.w2,g0x1,y]
