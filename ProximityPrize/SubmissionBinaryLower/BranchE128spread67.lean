import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false

section UnitBranchA32variationi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceA32variationi0b0x68:Rules53 .a 32 ⟨275626986,87813618,-134840195,33710274,33710424,-67420097,-5769009,0,19752046,23182935,0,5000000000,-32129864,9480978,2106880,0,1580160⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ezr,erz,z0x0,z0x1,z0x3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,z0x0,z0x1,z0x3,z0x4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,z0x0,z0x2,d0x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d0x0,d2x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x2,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d0x0,d2x0,d5x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d5x0,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x2,d2x0,d5x0,d6x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x2,d2x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,z0x0,z0x2,d0x0,d1x0,d1x1,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[z0x0,d1x1,d2x0,ve,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x2,d1x0,d2x0,d2x5,d3x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x2,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,z0x1,z0x2,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hk,g0x0,wax1,wax3,d1x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,g0x0,wax0,wax2,d0x0,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.cz,un,ut,hs,g0x0,wax0,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,d1x0]
     ·rcases step53 k (2) with d2x0|d2x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ie,hk,d0x0,d0x3,d1x0,d2x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0,d2x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hk,rv,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hk,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.cz,un,ut,hs,y,d1x0,d1x1,d2x0,d2x1,d4x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,d4x0]
       ·rcases step53 k (2) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ie,hk,d3x0,d3x3,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0,d5x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hk,rv,lmu,y,d0x0,d1x1]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,av,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax2,d2x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax2,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,g0x0,wax0,wax2,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,g0x0,wax0,wax1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchA32variationi0b068

section UnitBranchA64gapi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceA64gapi0b0x68:Rules53 .a 64 ⟨69400428,29696908,-38972872,7330552,24161883,-11020369,-10233386,-6120820,3328937,50,0,5000000000,-7057190,1597886,765644,0,266311⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hs,h.bi,h.so,h.cz,h.oddLimit,re,un,ut,erz,z0x0,z0x1,z0x3,d0x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,kz,z0x1,z0x3,d0x0,d0x1,d0x5,ve,vr,vw]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hs,h.bi,h.so,h.oddLimit,re,un,ut,erz,z0x0,z0x1,z0x3,z0x4,d0x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ya,kz,z0x1,z0x3,z0x4,d0x0,d0x1,d0x5,ve,vr,vw]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.oddLimit,un,ut,ya,erz,z0x0,z0x1,d0x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,z0x0,z0x1,d0x0,d0x1,d0x5,ve,vr,vw]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.oddLimit,un,ut,uv,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.oddLimit,un,ut,uv,ezr,erz,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,ez,kz,kwz,z0x0,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,cm,hg,z0x0,z0x1,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,cm,hg,z0x1,z0x2,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,cm,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,cm,hg,z0x0,z0x1,z0x2,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ya,cm,hg,her,z0x0,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.oddLimit,un,ut,uv,cm,hg,ef,hw,z0x1,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,ya,cm,hg,her,hw,z0x0,z0x1,d0x0]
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
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,hg,hs,hL,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hg,hs,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,hg,hs,wax0,wax1,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hg,hs,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,hg,hs,wax0,wax1,wax3,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (9) with d2x0|d2x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hk,wax0,d0x0,d2x0]
      ·rcases step53 w (21) with d3x0|d3x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.cz,h.oddLimit,un,ut,hg,hk,wax0,wax1,wax3,d0x0,d1x0,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.limit,h.oddLimit,un,ut,ya,hk,g0x0,wax1,wax3,d1x0,d3x0]
     ·have vr:=hv d1x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ya,hg,hk,wax0,wax1,wax3,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.oddLimit,re,un,ut,hk,g0x0,wax0,wax2,d0x0,d1x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,hk,g0x0,wax0,wax2,d1x0,d2x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.limit,h.oddLimit,un,ut,ya,hk,g0x0,wax0,wax2,d0x0,d2x0]
    ·have vr:=hv d0x0
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ya,hk,g0x0,wax0,wax2,d0x0,d0x1,d0x5,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,ue,ya,cm,hs,rv,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hs,lmu,g0x0,y,d0x0,d1x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hs,lmu,y,d0x0,d1x0,d2x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,cm,hk,lmu,y,d0x0,d1x0,d2x1]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hs,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.bi,h.cz,h.oddLimit,re,un,ut,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,hk,y,d1x0,d1x1,d2x0,d2x1,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,h.limit,h.oddLimit,un,ut,ya,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d5x0]
      ·have vr:=hv d3x0
       linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ya,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x1,d3x5,vr]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,cm,hk,rv,y,d1x0,d1x1,d2x1]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,ya,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax2,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hg,high.eq,wax0,wax2,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,ya,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 k (53) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d1x2,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d0x0,d1x2,d2x0]
     ·rcases step53 k (53) with d2x0|d2x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d0x0,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 r (43) with d4x0|d4x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d1x1,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x3,d2x0,d3x0,d4x0]
       ·rcases step53 w (86) with d4x0|d4x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,d1x1,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0,d4x0]
      ·rcases step53 k (53) with d3x0|d3x0
       ·rcases step53 r (44) with d4x0|d4x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d0x0,d1x1,d1x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 r (43) with d4x0|d4x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d1x1,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x3,d2x0,d3x0,d4x0]
       ·rcases step53 w (86) with d4x0|d4x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,d1x1,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0,d4x0]
      ·rcases step53 k (53) with d3x0|d3x0
       ·rcases step53 r (44) with d4x0|d4x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d0x0,d1x1,d1x2,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,ya,high.eq,high.w2,high.w5,g0x0,wax0,wax1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,ya,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ya,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ya,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ya,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchA64gapi0b068

section UnitBranchE128den67
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE128denx67:EvenRules53 128 ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.oddLimit,un,ut,erz,hz.hw,d0x0]
  ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
   rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,kz,d0x0,ve,vr,vw,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,d0x1,d1x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.oddLimit,re,un,ut,uk,hg,ie,hw,d0x0,d3x0]
     ·rcases step53 i (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,un,ut,hg,hw,d0x0,d2x0,d3x0,d4x0]
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.limit,un,ut,ya,hg,d2x0,d3x0]
     ·rcases step53 i (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.oddLimit,un,ut,hg,d1x0,d2x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.oddLimit,un,ut,hg,hw,d0x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.limit,un,ut,ya,hg,ie,d1x0,d5x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.oddLimit,un,ut,hg,hw,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.oddLimit,un,ut,hg,hw,d0x0,d2x0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 w (-1) with d4x0|d4x0
      ·rcases step53 k (1) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d0x3,d1x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d1x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d0x3,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,d0x0,d1x0,d2x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d2x0,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d3x0,d4x0]
     ·rcases step53 k (3) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x3,d1x0,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d4x0,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d5x0,d6x0]
       ·rcases step53 k (4) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d0x0,d0x3,d1x0,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (2) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hg,ie,hw,d0x0,d1x0,d7x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,d0x1,d1x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·rcases step53 k (76) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.b0,h.so,un,ut,ya,cm,hg,ie,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.so,un,ut,cm,hg,la,high.eq,d0x0,d1x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.b0,h.so,un,ut,ya,cm,hg,high.eq,d0x0,d1x0,d3x0,d4x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0]
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 p (810) with d6x0|d6x0
        ·rcases step53 r (89) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3,d6x0,d7x0]
        ·rcases step53 r (89) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d5x0,d7x0]
         ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x2,d7x0,d8x0]
          ·rcases step53 k (107) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0]
     ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0]
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 p (810) with d6x0|d6x0
        ·rcases step53 r (89) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d3x3,d6x0,d7x0]
        ·rcases step53 r (89) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d5x0,d7x0]
         ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,d0x0,d1x0,d2x0,d3x2,d7x0,d8x0]
          ·rcases step53 k (107) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d9x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.b0,h.so,un,ut,ya,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.b0,h.so,un,ut,ya,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.b0,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,d0x0,d2x1]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (51) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,d0x1,d0x3,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,ie,high.eq,d0x0,d0x1,d1x0,d2x0,d3x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1]
     ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.pay.pole.1,un,ie,high.eq,d0x0,d0x1,d1x0,d3x0,d3x1,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d1x0,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,d0x1,d1x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE128den67

section UnitBranchE128spread67
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE128spreadx67:EvenRules53 128 ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,un,yn,ay,erz,az,d0x0,d1x0]
   ·rcases step53 w (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.pay.pole.1,un,ay,ez,erz,kz,d1x1,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,d0x0,d1x1,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,d0x0,d2x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,d0x0,d2x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,d0x0,d2x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,d0x0,d2x0,d3x0]
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ay,ez,az,d0x0,d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,d0x0,d2x0,d3x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,ay,erz,az,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,un,ut,ue,yn,hg,ie,hw]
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
  ·rcases step53 r (102) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,d0x0,d1x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,un,ut,ay,cm,hg,la,high.eq,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,ay,cm,hg,high.eq,d0x0,d2x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,un,uv,ay,ie,high.eq,high.w2,high.w5,d0x0,d1x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.b0,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x1,d2x2,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d3x0,d3x1]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (42) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,lm,d2x1,d3x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d1x0,d2x1,d2x2,d3x0,d5x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d5x1,d5x2]
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (373) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d3x0,d5x3,d6x0,d7x0,d8x0]
         ·rcases step53 e (0) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d2x1,d3x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d0x0,d1x0,d3x0,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d6x0,d7x0]
         ·rcases step53 r (87) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d2x1,d3x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d4x0,d8x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0]
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d3x0,d4x0,d5x2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d4x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d2x1,d3x0,d4x0,d7x0]
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,d1x0,d2x1,d2x2,d3x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x1,d3x0,d8x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
    ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d3x0|d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d5x0]
       ·rcases step53 k (106) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d4x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ie,high.eq,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 p (821) with d8x0|d8x0
          ·rcases step53 a (5) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x0,d2x3,d3x0,d7x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d9x0,d10x0]
            ·rcases step53 r (88) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,high.eq,d2x0,d3x0,d7x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (44) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x2,d4x0,d6x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0,d12x0]
          ·rcases step53 a (5) with d9x0|d9x0
           ·rcases step53 p (827) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x0,d2x3,d3x0,d7x0,d9x0,d10x0]
            ·rcases step53 k (107) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d7x0,d9x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d1x0,d3x0,d4x0,d9x0,d11x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d9x0,d10x0]
            ·rcases step53 r (88) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,high.eq,d2x0,d3x0,d7x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (44) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x2,d4x0,d6x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0,d12x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d2x1,d4x0,d4x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d2x1,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ie,lm,high.w5,d0x0,d1x0,d3x0,d4x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (107) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,d0x0,d1x0,d2x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d4x0,d7x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x2,d4x0,d6x0,d8x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,d1x0,d2x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d7x0,d8x0]
          ·rcases step53 p (810) with d9x0|d9x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d10x0]
            ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x3,d9x0,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d11x0,d12x0]
              ·rcases step53 k (107) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x3,d9x0,d13x0]
           ·rcases step53 r (89) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d10x0]
            ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d4x0,d8x0,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d11x0,d12x0]
              ·rcases step53 k (107) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d4x0,d13x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x1]
    ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d3x0|d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d5x0]
       ·rcases step53 k (106) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d4x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ie,high.eq,d1x0,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases step53 p (821) with d8x0|d8x0
          ·rcases step53 a (5) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x0,d2x3,d3x0,d7x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d9x0,d10x0]
            ·rcases step53 r (88) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,high.eq,d2x0,d3x0,d7x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (44) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x2,d4x0,d6x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0,d12x0]
          ·rcases step53 a (5) with d9x0|d9x0
           ·rcases step53 p (827) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x0,d2x3,d3x0,d7x0,d9x0,d10x0]
            ·rcases step53 k (107) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d7x0,d9x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d1x0,d3x0,d4x0,d9x0,d11x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d9x0,d10x0]
            ·rcases step53 r (88) with d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,high.eq,d2x0,d3x0,d7x0,d9x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (44) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x2,d4x0,d6x0,d11x0,d12x0]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x0,d4x0,d6x0,d12x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d2x1,d4x0,d4x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,d2x1,d3x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ie,lm,high.w5,d0x0,d1x0,d3x0,d4x0,d5x0,d6x0]
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (107) with d9x0|d9x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,d0x0,d1x0,d2x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d4x0,d7x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d2x2,d4x0,d6x0,d8x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,d1x0,d2x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d7x0,d8x0]
          ·rcases step53 p (810) with d9x0|d9x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d10x0]
            ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x3,d9x0,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d11x0,d12x0]
              ·rcases step53 k (107) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x3,d9x0,d13x0]
           ·rcases step53 r (89) with d10x0|d10x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,d7x0,d10x0]
            ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,high.eq,d0x0,d1x0,d4x0,d8x0,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d11x0,d12x0]
              ·rcases step53 k (107) with d13x0|d13x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.pay.pole.1,un,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d11x0,d12x0,d13x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,un,ay,high.eq,high.w5,d0x0,d1x0,d4x0,d13x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d3x0,d4x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE128spread67
