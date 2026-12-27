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
theorem BillPJoin73h128p160d:Rules53 .p 128 ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,un,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,un,ezr,erz,z0x0,z0x1,z0x2,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,un,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,re,ezr,erz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.oddLimit,yn,ez,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,uv,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.limit,av,kwz,z0x0,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,uk,ez,kwz,z0x0,z0x1,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitMultiple53 hb0 (by decide) (-3) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,uv,ez,kwz,z0x1,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d2x0,d4x0,d5x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,ez,z0x1,d0x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,z0x0,z0x1,d0x0,d1x0,d2x0,d6x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,ut,ay,z0x1,d0x0,d1x0,d3x0,d4x0,d4x1,d5x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,ut,ez,z0x1,d0x0,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,ut,z0x0,z0x1,d0x0,d1x0,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,um,z0x0,z0x1,d1x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,ez,az,z0x0,z0x1,d1x0,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,ut,ez,z0x0,z0x1,d4x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,ut,ez,z0x0,z0x1,d4x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,ut,ez,z0x0,z0x1,d4x0,d4x1,d4x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,uv,uk,z0x0,z0x1,d0x0,d2x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,av,z0x0,z0x1,d1x1,d1x3,ve,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,av,kz,z0x0,z0x1,d1x1,ve,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,uv,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,av,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,uv,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,av,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,uv,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases step53 r (129) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 k (64) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·linarith only[h.q.hX,h.q.hv.1,h.b0,h.so,av,cm,her,z0x0,z0x1,z0x2,d0x0,d3x0,d5x0,d7x0]
          ·linarith only[h.q.hX,h.q.he.2,cm,ie,her,hw,z0x0,z0x1,z0x2,d3x0,d4x0,d7x0]
         ·rcases step53 i (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,ya,hg,ef,z0x0,z0x1,z0x2,d0x0,d4x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,ya,cm,hw,z0x0,z0x1,z0x2,d0x0,d1x0,d4x0,d6x0,d7x0]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,cm,her,z0x0,z0x1,z0x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[hg,hw,d0x0,d1x0,d4x2]
      ·linarith only[h.q.ha,hw,d0x0,d1x0,d3x0]
      ·linarith only[h.q.ha,hw,d0x0,d1x0,d3x0]
      ·linarith only[h.q.ha,hw,d0x0,d1x0,d3x0]
     ·linarith only[hg,z0x0,d0x0,d1x0,d2x1,d2x3]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·linarith only[h.q.he.2,d1x0,d5x0]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,ut,cm,z0x0,z0x1,z0x2,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·linarith only[h.q.he.2,d1x0,d5x0]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,uv,cm,ef,z0x1,z0x2,d2x0,d3x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·linarith only[h.q.he.2,d1x0,d4x0]
       ·rcases step53 k (66) with d5x0|d5x0
        ·linarith only[h.q.hX,h.q.hi,av,cm,ie,z0x0,z0x1,z0x2,d2x0,d3x1,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,uv,cm,z0x0,z0x1,z0x2,d2x0,d4x0,d5x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,uv,cm,ef,gr,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,av,hg,hs,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,uv,hg,hs,hX,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,av,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,uv,hg,hs,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,av,hg,hs,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.limit,av,hg,ie,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,re,um,cm,ie,hs,lmu,xmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.q.hK,um,cm,ie,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases step53 k (0) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.b0,h.so,re,cm,hk,g0x0,wax0,wax1,wax2,d3x0,d4x0,d5x0]
         ·rcases step53 k (-1) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hs,re,ie,hk,d6x0]
          ·linarith only[h.q.he.2,re,cm,ie,hk,g0x0,wax1,wax2,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,re,uk,cm,hk,g0x0,wax0,wax1,wax2,d1x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,ue,cm,hk,g0x0,wax0,wax1,wax2,d1x0,d3x0]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,av,cm,hs,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.he.2,vr,d3x0]
       ·rcases step53 k (2) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hi,av,ie,hk,g0x0,wax1,wax2,d1x1,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,uv,cm,hk,g0x0,wax0,wax1,wax2,d3x0,d4x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,h.b0,h.so,um,cm,hs,hL,hX,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hs,h.limit,av,cm,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,av,hg,hw,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 r (127) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
       ·linarith only[h.q.he.2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,av,hw,high.eq,wax0,wax1,wax2,d3x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d2x2]
    ·linarith only[hg,hw,high.eq,wax0,d0x1,d0x3]
   ·rcases step53 r (116) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,av,hg,la,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,av,cm,high.eq,g0x0,wax0,wax1,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (51) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.he.2,h.b0,h.so,cm,la,high.eq,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,av,hg,high.eq,wax0,wax1,wax2,wax3,d3x0]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,uv,cm,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,un,av,hg,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,uv,cm,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,av,cm,lm,high.eq,g0x0,wax0,wax1,d1x0]
      ·linarith only[d0x0,d1x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,av,cm,high.eq,high.w2,g0x0,wax0,wax1,d0x2,d1x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,uv,cm,high.eq,high.w2,g0x0,wax0,wax1,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,av,cm,lm,high.eq,g0x0,wax0,wax1,d1x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,ut,cm,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,ut,cm,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,av,cm,lm,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,av,lm,high.w5,g0x0,g0x1,y,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,av,high.eq,high.w2,high.w5,g0x0,g0x1,y,d0x0,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,av,lm,high.w5,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d3x0,d4x0,d5x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (256) with d7x0|d7x0
          ·linarith only[h.q.hi,h.b0,h.so,av,lm,high.eq,g0x0,g0x1,y,d0x1,d0x2,d1x0,d2x0,d7x0]
          ·linarith only[h.q.hi,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d6x0,d7x0]
         ·rcases step53 i (0) with d7x0|d7x0
          ·rcases step53 k (256) with d8x0|d8x0
           ·linarith only[h.q.hv.1,h.b0,h.so,ya,lm,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ya,cm,high.eq,y,d0x0,d0x1,d0x2,d1x0,d3x0,d6x0,d8x0]
          ·rcases step53 k (255) with d8x0|d8x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,ya,ie,lm,high.eq,d0x0,d6x0,d8x0]
           ·linarith only[h.q.he.2,h.q.hv.2,ya,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x0,d6x0,d7x0,d8x0]
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[h.q.hv.1,av,d4x0,d5x0,d6x0]
         ·rcases step53 r (256) with d7x0|d7x0
          ·linarith only[h.q.hi,av,lm,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d7x0]
          ·linarith only[h.q.hi,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0,d7x0]
        ·rcases step53 r (256) with d6x0|d6x0
         ·linarith only[h.q.hi,av,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d5x1,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d5x2,d6x0]
        ·rcases step53 k (256) with d6x0|d6x0
         ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d2x0,d4x0,d5x1,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,high.eq,g0x0,g0x1,y,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,ie,lm,g0x0,d0x0,d4x0,d5x1]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·linarith only[h.q.hv.2,h.b0,h.so,ut,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d4x0,d4x1,d4x2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[ay,d4x1,d5x0]
        ·rcases step53 i (0) with d6x0|d6x0
         ·rcases step53 k (256) with d7x0|d7x0
          ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,ya,lm,g0x0,d0x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hi,ut,ya,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d4x0,d5x0,d7x0]
         ·rcases step53 k (255) with d7x0|d7x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,ya,ie,lm,high.eq,d0x0,d5x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hv.2,ut,ya,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d4x0,d5x0,d6x0,d7x0]
      ·rcases step53 k (255) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,ie,lm,high.w5,d0x0,d3x2,d4x0]
       ·rcases step53 r (257) with d5x0|d5x0
        ·linarith only[high.eq,g0x0,d0x0,d3x2,d4x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
         ·linarith only[h.q.he.2,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,uv,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d6x0]
    ·rcases splitGap53 h.q.hp (by decide) (128) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,av,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d2x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,uv,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,av,cm,la,high.eq,high.w2,g0x1,y]
