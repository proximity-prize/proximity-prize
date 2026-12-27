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
theorem BillPJoin73h128p148:Rules53 .p 128 ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩:=by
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
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.bi,h.so,ez,ezr,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,re,ez,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.bi,h.so,re,un,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.bi,h.so,ez,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[un,d1x0,d3x4]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hs,h.so,h.pay.pole.1,re,ezr,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.bi,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d3x0,d4x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.bi,h.so,ut,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ezr,z0x0,z0x1,z0x2,z0x3,d0x1,d2x1,ve,vr]
   ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,ut,av,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.bi,h.so,ez,ezr,z0x0,z0x1,z0x2,z0x4,d0x0,d1x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,re,ez,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.bi,h.so,re,un,ezr,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.bi,h.so,ez,erz,z0x0,z0x1,z0x2,z0x4,d1x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[un,d1x0,d3x4]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hs,h.so,h.pay.pole.1,re,ezr,z0x0,z0x1,z0x2,z0x4,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x4,d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.bi,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d2x0,d3x0,d4x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.bi,h.so,ut,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,d3x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ezr,z0x0,z0x1,z0x2,z0x4,d0x1,d2x1,ve,vr]
   ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,ut,av,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,re,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hs,h.bi,re,ut,ez,erz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.limit,re,ut,ez,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.bi,h.so,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.bi,h.so,ut,ez,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.bi,h.so,ut,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pole.1,ut,uv,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,ut,cm,ie,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,ut,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·linarith only[h.q.hX,h.q.he.1,h.so,ut,cm,her,z0x0,z0x1,z0x2,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hX,h.q.he.2,h.bi,ut,cm,her,hw,z0x0,z0x1,z0x2,d1x0,d2x0,d5x0]
       ·rcases step53 b (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,ut,ya,hg,ie,ef,z0x0,z0x1,z0x2,d0x0,d1x0,d4x0,d5x0]
        ·linarith only[h.q.hX,h.q.he.2,h.bi,ut,ya,cm,hw,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,av,cm,ef,hw,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
    ·rcases step53 r (129) with d2x0|d2x0
     ·linarith only[hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·linarith only[h.q.he.2,d2x0,d4x0]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,av,cm,ie,z0x0,z0x1,z0x2,d1x1,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d1x1,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d1x1,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d1x1,d3x0,d3x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,ut,cm,gr,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,hg,hs,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,ut,hg,hs,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,ut,hg,hs,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,av,hg,hs,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,ut,hg,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.so,h.pay.pole.1,re,av,cm,hs,lmu,xmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,ut,cm,ie,hs,g0x0,wax0,wax1,wax2,d0x0,d3x0]
       ·rcases step53 k (-1) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hs,re,ie,hk,d4x0]
        ·rcases step53 b (0) with d5x0|d5x0
         ·linarith only[h.bi,h.so,re,ut,cm,hk,g0x0,wax0,wax1,wax2,d1x0,d4x0,d5x0]
         ·linarith only[h.q.he.2,h.bi,re,ut,cm,hk,g0x0,wax0,wax1,wax2,d1x0,d4x0,d5x0]
      ·linarith only[h.q.he.2,h.bi,re,ut,uk,cm,ie,hk,g0x0,wax0,wax1,wax2,d1x0,d2x0]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,h.pay.pole.1,av,cm,hs,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.he.2,vr,d3x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,av,cm,ie,hs,g0x0,wax1,wax2,d1x1,d2x0,d3x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.so,h.pay.pole.1,av,hs,hL,hX,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.limit,h.pay.pole.1,h.oddLimit,av,yn,cm,hs,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hs,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.pay.pole.1,um,hg,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (63) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.so,ut,cm,ie,hw,g0x0,wax0,wax1,wax2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1]
   ·rcases step53 r (102) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·linarith only[d2x0,d3x0,d4x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.bi,h.so,ay,cm,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d4x0,d5x0]
         ·rcases step53 k (76) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,ya,ie,high.eq,wax0,wax1,wax2,wax3,d0x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,ya,cm,high.eq,wax0,wax1,wax2,wax3,d1x0,d4x0,d5x0,d6x0]
       ·linarith only[h.q.he.2,h.bi,h.so,ut,cm,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d3x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·linarith only[ay,d3x1,d4x0]
        ·rcases step53 k (76) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,ut,hg,ie,high.eq,wax0,wax1,wax2,wax3,d3x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,ut,ya,high.eq,wax0,wax1,wax2,wax3,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,um,lm,wax0,wax1,wax2,wax3,d0x0,d3x2]
      ·rcases splitGap53 h.q.hp (by decide) (51) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,av,hg,high.eq,wax0,wax1,wax2,wax3,d2x0,d2x1,d3x0]
       ·linarith only[h.q.he.2,h.bi,h.so,uv,av,cm,ie,high.eq,wax0,wax1,wax2,wax3,d2x0,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,av,cm,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d1x1,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.so,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,ut,cm,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,av,cm,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
      ·linarith only[d0x0,d1x4]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,ut,cm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d0x2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,ut,cm,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pole.1,av,cm,high.eq,high.w2,g0x0,wax0,wax1,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,ut,cm,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d0x2]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,ut,cm,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d0x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,av,cm,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hs,h.bi,h.so,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,ut,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.he.2,h.bi,h.so,cm,ie,lm,high.eq,g0x0,y,d0x1,d0x2,d3x0,d4x0,d5x0]
        ·linarith only[un,d3x0,d5x4]
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (256) with d5x0|d5x0
        ·linarith only[h.bi,h.so,ut,cm,ie,g0x0,y,d0x0,d0x1,d0x2,d3x0,d4x0,d5x0]
        ·linarith only[h.bi,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d2x1,d2x2,d3x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (128) with d5x0|d5x0
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,um,cm,high.w2,g0x0,y,d0x0,d0x1,d0x2,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,um,ie,g0x0,g0x1,y,d0x0,d0x1,d0x2,d4x3,d5x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (512) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
        ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,d2x1,d5x0]
        ·linarith only[h.bi,h.so,h.pay.pole.1,cm,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d3x0,d4x0,d5x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,ay,high.eq,g0x0,d0x0,d2x1,d4x0,d5x0]
        ·rcases step53 b (0) with d6x0|d6x0
         ·linarith only[h.q.he.2,h.so,ut,cm,g0x0,y,d0x0,d0x1,d0x2,d2x1,d3x0,d4x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hv.2,h.bi,d2x1,d6x0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,high.eq,g0x0,d0x0,d2x2,d3x1,d3x3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 k (255) with d4x0|d4x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ya,ie,lm,g0x0,g0x1,y,d0x1,d0x2,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 k (255) with d4x0|d4x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,ut,ya,lm,high.w5,g0x1,y,d0x0,d0x1,d0x2,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.bi,h.so,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x1,d4x0]
    ·rcases step53 r (257) with d2x0|d2x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,av,lm,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,uv,lm,high.eq,g0x0,g0x1,y,d0x1,d0x2,d1x0,d1x1,d2x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,av,lm,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,av,cm,la,high.eq,high.w2,high.w5,g0x1,y]
