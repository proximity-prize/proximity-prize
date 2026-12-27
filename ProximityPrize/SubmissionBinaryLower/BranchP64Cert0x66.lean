import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
section ProofsBranchP64Cert0x66
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperP640x66:Rules53 .p 64 ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases step53 r (65) with d1x0|d1x0
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hs,g0x0,wax0,wax1,wax2,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hs,hL,hX,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hk,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,la,high.eq,wax0,wax1]
   ·rcases step53 w (76) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,un,ut,yn,ya,hg,la,high.eq,wax0,wax1,wax2,wax3,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0]
     ·exfalso;linarith only[high.eq,g0x0,wax0,d0x0,d1x1,d1x3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,yn,ya,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,high.w2,high.w5,g0x0,wax0,wax1,d0x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 w (85) with d4x0|d4x0
         ·exfalso;linarith only[h.q.ha,hg,high.eq,wax0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,d0x1,d0x2,d1x0,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax1,eq7,d0x2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,d0x1,d0x2,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d1x0,d1x1,d1x5,d2x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,yn,ya,high.eq,g0x0,wax1,eq7,d1x0,d2x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d2x0]
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d0x3,d2x0,d3x0,d4x0]
         ·rcases step53 r (44) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,d1x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d1x0,d5x0]
        ·rcases step53 w (86) with d4x0|d4x0
         ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d0x1,d2x0,d4x0]
         ·rcases step53 r (44) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,d1x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d1x0,d5x0]
      ·exfalso;linarith only[ie,high.w2,d0x1,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d2x0]
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d0x3,d2x0,d3x0,d4x0]
         ·rcases step53 r (44) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,d1x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d1x0,d5x0]
        ·rcases step53 w (86) with d4x0|d4x0
         ·exfalso;linarith only[h.q.he.1,ya,hg,high.eq,d0x1,d2x0,d4x0]
         ·rcases step53 r (44) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,d1x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d1x0,d5x0]
      ·exfalso;linarith only[ie,high.w2,d0x1,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,d0x1,d0x2,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5,d2x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,high.eq,high.w2,g0x1,y]
theorem capP64volumex65:Rules53 .p 64 ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,un,yn,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·rcases step53 r (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,re,ut,yn,ezr,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,yn,ez,erz,z0x0,z0x1,z0x2,z0x3,d1x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,un,yn,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0]
   ·rcases step53 r (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,re,ut,yn,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,un,ut,yn,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,re,un,ut,yn,ez,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,un,ut,yn,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,ut,yn,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,un,ut,yn,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-3) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,ez,kwz,z0x1,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,av,uk,ay,ez,az,z0x1,d0x0,d1x0,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pole.1,ut,yn,z0x1,d0x0,d1x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x1,d2x1,d3x0,d5x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,kz,z0x0,z0x1,d0x0,d4x0,d4x5,ve]
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,kwz,z0x1,d0x0,d1x0,d3x0,d4x0,d5x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exfalso;linarith only[ya,d3x0,d5x1]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d3x0,d4x0,d5x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x1,d2x1,d2x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,yn,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,cm,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,yn,cm,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,cm,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases step53 k (32) with d3x0|d3x0
      ·rcases step53 b (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.cz,un,ut,yn,ef,her,z0x0,z0x1,z0x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,un,ut,yn,her,hw,z0x0,z0x1,z0x2,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,yn,her,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
    ·rcases step53 r (65) with d2x0|d2x0
     ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d1x0,d1x5,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,yn,cm,ef,gr,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,yn,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.so,h.cz,re,un,ut,yn,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,yn,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·rcases step53 w (1) with d3x0|d3x0
       ·linarith only[h.q.hc,h.bi,h.cz,re,un,ut,yn,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,hk,g0x0,wax0,wax1,wax2,d3x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.bi,h.so,h.cz,re,un,ut,ue,yn,cm,hk,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,h.cz,un,ut,uv,ay,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·rcases step53 w (83) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,ie,g0x0,wax0,wax1,wax2,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,yn,ay,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,ay,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 a (0) with d3x0|d3x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax1,eq7,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax0,wax1,d0x1,d0x2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,d2x0,d2x1,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax1,eq7,d1x0,d2x0,d3x0]
       ·exfalso;linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
      ·rcases step53 k (68) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,eq7,d0x1,d0x2,d1x0,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
      ·rcases step53 k (68) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,eq7,d0x1,d0x2,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,yn,ay,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,yn,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.he.2,h.bi,h.so,h.cz,av,yn,lm,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d3x0]
      ·rcases step53 r (128) with d4x0|d4x0
       ·linarith only[h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,yn,ie,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,yn,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x2,d4x0]
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,d2x1,d4x0]
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exfalso;linarith only[d2x0,d5x0]
        ·rcases step53 w (256) with d6x0|d6x0
         ·linarith only[h.q.hi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x2,d3x0,d4x0,d6x0]
         ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hi,h.cz,h.pay.pole.1,ut,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d3x0,d5x1,d5x2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[ay,d5x1,d6x0]
         ·rcases step53 k (128) with d7x0|d7x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pole.1,ut,lm,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x0,d5x1,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d5x1,d6x0,d7x0]
      ·exfalso;linarith only[h.q.he.2,h.bi,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,yn,ay,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchP64Cert0x66

section ProofsBranchE32Cert1x66
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE32gap0x66:EvenRules53 32 ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,un,ut,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,cm,hg,ie,la,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,un,ut,yn,hg,la,high.eq,d0x0,d1x0,d5x0]
       ·exfalso;linarith only[high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,ie,la,hw,high.eq,d0x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,d0x0,d3x0,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[d2x1,d6x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d1x0,d5x1,d5x2,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d3x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,d2x0,d5x1,d6x0]
        ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x0,d5x1,d5x2,d6x0]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
      ·exfalso;linarith only[d3x0,d4x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
      ·exfalso;linarith only[d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d2x0,d3x3,d6x0,d7x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exfalso;linarith only[ay,d6x0,d7x0]
         ·rcases step53 r (23) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d6x0,d8x0]
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
       ·exfalso;linarith only[d3x1,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exfalso;linarith only[ay,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d5x0,d7x0]
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d8x0]
          ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x2,d4x1,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
theorem peakE32gap1x66:EvenRules53 32 ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hr,h.b0,h.bi,h.so,un,ut,ue,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,cm,hg,ie,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,un,ut,yn,hg,la,high.eq,d0x0,d1x0,d5x0]
       ·exfalso;linarith only[high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,ie,hw,high.eq,d0x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,d0x0,d3x0,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[d2x1,d6x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,cm,hg,high.eq,d0x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d1x0,d5x1,d5x2,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d3x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,d2x0,d5x1,d6x0]
        ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x0,d5x1,d5x2,d6x0]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,yn,high.eq,high.w2,d0x0,d1x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,d0x0,d1x0,d4x0,d5x2,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
      ·exfalso;linarith only[d3x0,d4x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x2,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x2,d6x0]
      ·exfalso;linarith only[d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d2x0,d3x3,d6x0,d7x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exfalso;linarith only[ay,d6x0,d7x0]
         ·rcases step53 r (23) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d6x0,d8x0]
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
       ·exfalso;linarith only[d3x1,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exfalso;linarith only[ay,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d5x0,d7x0]
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d8x0]
          ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x2,d4x1,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
theorem peakE32gap2x66:EvenRules53 32 ⟨228331811,109155732,-136448701,56819618,37708716,-66580389,-54969961,1643961,15412189,80554161,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,un,ut,ue,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,cm,hg,ie,la,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ay,cm,hg,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,un,ut,yn,hg,la,high.eq,d0x0,d1x0,d5x0]
       ·exfalso;linarith only[high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,yn,ie,la,hw,high.eq,d0x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d5x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,cm,hg,d0x0,d3x0,d4x0,d5x0,d6x0]
        ·exfalso;linarith only[d2x1,d6x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,d2x0,d5x1,d6x0]
        ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x0,d5x1,d5x2,d6x0]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d5x1]
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x0,d6x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
      ·exfalso;linarith only[d3x0,d4x0]
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exfalso;linarith only[d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d5x1]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,d3x1,d3x2,d5x1,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d6x0]
      ·exfalso;linarith only[d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d2x0,d3x3,d6x0,d7x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hi,d2x0,d4x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exfalso;linarith only[ay,d6x0,d7x0]
         ·rcases step53 r (23) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d6x0,d8x0]
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d10x0]
       ·exfalso;linarith only[d3x1,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exfalso;linarith only[ay,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.2,hg,lm,d2x0,d4x1,d5x0,d7x0]
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d8x0]
          ·exfalso;linarith only[h.q.hi,high.eq,d1x0,d2x0,d3x2,d4x1,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x0,d3x1,d4x1,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.1,ay,high.eq,d1x0,d4x1,d5x0,d8x0]
        ·exfalso;linarith only[d3x1,d6x0]
        ·exfalso;linarith only[ay,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,ie,d0x0,d1x0,d3x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d9x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d6x0,d8x0]
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exfalso;linarith only[ay,d7x0,d8x0]
          ·rcases step53 r (25) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d9x0]
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d8x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d12x0,d13x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE32Cert1x66
