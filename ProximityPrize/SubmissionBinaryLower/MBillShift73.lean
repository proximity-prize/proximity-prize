import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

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
theorem JoinG73p128x338psismall:MixRules62 .psi 128 ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.so,h.q.hc,h.bi,h.q.hv.1,ezr,d1x0,z0x0,z0x1,z0x3,ez,d0x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hv.2,re,uk,h.q.hc,h.so,h.q.hv.1,z0x0,d2x0,z0x1,z0x3]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[z0x0,d3x0,d2x0,ezr,h.q.hc,h.bi,d4x0,re,z0x1,z0x3]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[z0x0,d6x0,d3x0,h.q.hc,h.bi,d2x0,d5x0,d4x0,z0x1,z0x3]
         ·linarith only[d6x0,z0x0,erz,ez,h.q.hc,h.bi,h.q.hv.1,ue,z0x1,z0x3]
        ·linarith only[z0x0,ezr,ez,h.q.hc,h.bi,h.q.hv.1,h.so,d5x0,z0x1,z0x3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[d3x4,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hv.2,re,h.q.hc,h.so,h.q.hv.1,z0x0,uk,z0x1,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[z0x0,d2x0,ezr,h.q.hc,h.bi,d3x0,d1x0,re,z0x1,z0x3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x1,z0x0,d4x0,d2x0,h.q.hc,h.bi,ay,ez,d0x0,ut,z0x1,z0x3,erz,d3x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[d1x0,d5x0,z0x0,h.q.hc,h.bi,d2x0,d3x0,d0x0,ut,z0x1,z0x3]
        ·linarith only[z0x0,erz,d5x0,h.q.hc,h.bi,ez,h.q.hv.1,ue,z0x1,z0x3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d0x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,uv,z0x1,z0x3,d2x1]
   ·linarith only[h.so,d0x1,ez,z0x0,h.q.hc,h.bi,d0x0,d0x2,ut,z0x1,z0x3,erz,ezr]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,erz,d0x0,h.so,z0x1,z0x3,ezr,d0x1]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,erz,d0x0,h.so,z0x1,z0x3,ezr,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,erz,h.q.he.1,d0x0,ut,z0x1,z0x3,h.so,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,h.so,h.q.he.1,erz,d0x0,ut,z0x1,z0x3,d0x1]
  ·linarith only[ez,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ezr,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ezr,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,ezr,h.q.hL,z0x1,h.q.hv.1,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.bi,kz,uk,h.q.hL,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[uk,d0x0,ie,h.q.hi,h.so,h.q.hc,h.bi,h.q.hv.2,h.q.hL,z0x1,h.q.hK,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.ha,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,av,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hc,h.bi,ie,d0x0,uv,h.q.hL,z0x1,h.q.hv.1,hg]
   ·rcases splitGap53 h.q.hp (by decide) (70) with d1x0|d1x0
    ·rcases step53 r (140) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,z0x0,h.so,h.q.ha,h.q.hv.2,h.b0,d0x0,d2x0,hg]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[cm,z0x0,d2x0,h.q.hv.2,d3x0,d4x0,h.bi,h.so,d5x0,h.q.hL,z0x1,d1x0]
        ·exfalso;linarith only[hg,z0x0,h.q.hv.2,d5x2,h.so,h.b0,h.q.hv.1,d0x0,h.q.he.2,d1x0]
       ·exfalso;linarith only[gr,d1x0,h.q.he.2,d4x0]
       ·exfalso;linarith only[gr,h.q.he.2,d1x0,d4x0]
       ·exfalso;linarith only[gr,h.q.he.2,d1x0,d4x0]
      ·exfalso;linarith only[hg,z0x0,h.q.he.2,d1x0,d3x3,d3x1,d0x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[cm,z0x0,h.so,ie,d1x0,d2x0,h.bi,h.q.hi,h.q.he.1,h.q.hL,z0x1,d3x0]
      ·linarith only[hg,z0x0,ie,d3x2,h.so,h.q.hc,h.bi,h.q.he.1,d0x0,uv,h.q.hL,z0x1,h.q.hv.1]
     ·linarith only[h.q.hv.1,z0x0,d2x1,h.q.ha,d0x0,ie,h.bi,h.so,h.q.he.1,av,h.q.hL,z0x1,d2x0]
     ·linarith only[d2x1,h.q.he.1,h.so,h.q.ha,d0x0,z0x0,h.bi,ie,h.q.hv.1,av,h.q.hL,z0x1,d2x0]
     ·linarith only[z0x0,h.q.he.1,h.so,h.q.ha,d2x1,d0x0,h.bi,ie,h.q.hv.1,av,h.q.hL,z0x1,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,her,gr,h.bi,h.q.he.1,h.q.hi,h.q.hc,d0x1,z0x2,um,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,uv,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.bi,ie,h.q.hv.1,av,wax0,wax1,lmu2,d1x0,hg]
     ·linarith only[hk,h.q.hv.1,d1x0,h.q.hc,h.bi,ie,uv,wax0,wax1,lmu,h.so,hg]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,d0x0,h.q.ha,d2x0,h.q.hc,h.bi,h.q.hv.1,ie,h.q.he.1,wax1,wax0,lmu2,av,hg]
      ·linarith only[h.so,hk,d0x0,h.q.hc,h.bi,ie,uv,wax0,wax1,lmu2,d2x0,h.q.hv.1,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[d1x0,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.bi,h.q.hv.1,av,ie,wax1,wax0,hk,hg]
      ·linarith only[h.so,d1x0,hk,h.q.hc,h.bi,uv,ie,wax1,wax0,d2x0,h.q.hv.1,hg]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.bi,ie,h.q.hv.1,av,wax3,wax0,hg,d1x0,wax1]
     ·linarith only[h.so,hk,um,d1x0,h.q.hc,h.bi,ie,uv,wax3,wax0,hg,wax1]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.so,hk,d0x0,g0x0,h.bi,ie,uv,wax3,lmu2,cm,h.q.hv.1,d1x0]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.q.he.1,d1x0,h.q.ha,d2x0,h.q.hc,h.bi,h.q.hv.1,av,wax3,ie,hg,wax0,hk,h.so]
      ·linarith only[h.so,hk,h.q.hc,h.bi,ie,uv,wax3,wax0,hg,d1x0,d2x0,h.q.hv.1]
   ·rcases nu2 with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hr,g0x0,h.bi,ie,h.q.hi,av,cm,d0x0,lmu2,wax3]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.so,hk,d1x0,g0x0,h.bi,ie,uv,cm,d0x0,lmu2,h.q.hv.1,wax3]
     ·linarith only[h.q.hr,re,ur,ie,g0x0,h.bi,h.so,h.q.hi,hk,cm,d1x0,wax3]
   ·linarith only[h.bi,h.q.hr,re,ur,ie,g0x0,h.q.hi,h.so,hk,cm,wax0,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hv.1,h.bi,ie,cm,av,hL,y,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.bi,h.q.hi,ie,h.q.he.1,y,h.q.hr,lmu2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.ha,d1x0,h.so,h.bi,h.q.hv.1,ie,h.q.he.1,lmu,y,lmu2,av,g0x0]
    ·linarith only[h.so,hk,ue,d0x0,ie,h.bi,h.q.he.1,cm,h.q.hr,y,lmu2,d1x0,h.q.hi,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,av,un,la,h.so,h.q.hc,ie,h.q.hv.1,hg,high.eq,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exfalso;linarith only[d1x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
     ·linarith only[high.eq,la,av,h.q.hv.1,h.q.hc,h.q.hv.2,d1x0,hg,d0x0,un,h.q.hL,wax1,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[d2x0,d1x0,d3x0]
       ·rcases step53 k (70) with d4x0|d4x0
        ·linarith only[d1x0,d4x0,d0x0,g0x0,cm,h.so,h.q.hv.1,h.b0,h.q.hL,wax1,ie,wax0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[d0x0,d5x0,h.bi,g0x0,cm,d4x0,d1x0,h.q.hL,wax1,h.q.he.1,wax0]
         ·exfalso;linarith only[d5x4,d2x0]
      ·linarith only[d0x0,high.eq,h.q.hi,d2x0,g0x0,h.bi,wax0,ie,h.q.he.1,h.q.hL,wax1,d1x0,cm]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[ay,d2x1,d3x0]
       ·rcases step53 r (116) with d4x0|d4x0
        ·exfalso;linarith only[h.so,wax0,d2x1,h.q.hv.1,ie,h.b0,high.eq,hg,d0x0,d4x0]
        ·linarith only[d4x0,ie,d1x0,h.so,wax0,g0x0,h.bi,high.eq,cm,h.q.hL,wax1,h.q.hi,d2x1]
      ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d2x2,hg,h.q.hv.1,wax0]
     ·linarith only[hg,h.so,high.eq,d1x2,uv,h.q.hc,h.bi,wax0,h.q.he.1,ie,h.q.hv.1,h.q.hL,wax1]
   ·linarith only[h.bi,high.eq,h.so,h.q.he.1,h.q.hv.1,h.q.hc,ie,hg,av,un,wax1,wax3,wax0]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.so,d0x0,h.q.ha,high.eq,h.q.hc,h.q.he.2,hg,ie,av,h.q.hL,wax2,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.b0,ie,d0x0,h.q.hv.1,d3x0,h.so,wax0]
        ·linarith only[d4x0,d2x0,g0x0,h.bi,cm,d0x0,h.so,d1x0,h.q.hL,wax2,h.q.hv.2,wax0]
       ·linarith only[h.q.he.1,d0x0,d1x0,g0x0,h.bi,d2x0,cm,d3x0,h.q.hL,wax2,wax0]
      ·linarith only[ie,high.eq,h.q.hi,h.so,d2x1,h.q.hc,d2x0,h.bi,hg,d1x0,h.q.hL,wax2,wax0]
     ·rcases step53 r (91) with d2x0|d2x0
      ·linarith only[high.eq,h.so,d1x2,h.q.hv.1,h.q.hc,d2x0,ie,hg,h.bi,um,h.q.hL,wax2,wax0]
      ·linarith only[d2x0,h.so,uv,g0x0,cm,ie,h.q.he.1,h.bi,d1x0,h.q.hL,wax2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
        ·rcases step53 r (86) with d5x0|d5x0
         ·exfalso;linarith only[hg,h.q.hv.2,ie,d0x0,av,d5x0,lm,h.q.hv.1,d3x0]
         ·linarith only[h.q.hv.2,cm,d4x0,high.w5,d5x0,g0x0,h.bi,um,wax1,wax2,d2x0,wax0]
        ·linarith only[cm,uv,high.w5,g0x0,h.bi,ie,d0x0,d4x0,h.q.hi,d3x0,wax1,wax2,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,hg,high.w2,lm,h.bi,h.q.hv.1,d4x0,av,wax1,wax2,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (106) with d6x0|d6x0
          ·linarith only[d6x0,cm,high.eq,ie,d4x0,g0x0,h.bi,lm,h.q.he.2,d5x0,wax1,wax2,wax0]
          ·linarith only[d4x0,h.q.he.1,wax0,cm,g0x0,h.bi,d2x0,d6x0,d5x0,wax1,wax2]
         ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
          ·rcases step53 r (86) with d7x0|d7x0
           ·exfalso;linarith only[hg,d5x2,d4x0,h.q.hv.1,ie,lm,d7x0]
           ·linarith only[d2x0,cm,h.q.hv.2,d7x0,d6x0,g0x0,h.bi,high.eq,lm,um,wax1,wax2,wax0]
          ·linarith only[d6x0,cm,high.w5,h.q.hi,g0x0,h.bi,ie,d2x0,um,wax1,wax2,wax0]
      ·exfalso;linarith only[d2x4,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·linarith only[av,h.q.hv.2,d0x1,lm,h.q.hc,h.bi,hg,h.q.he.2,un,wax1,wax2,d1x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[high.eq,d2x0,h.q.he.1,g0x0,h.bi,d0x1,cm,d0x0,ut,wax1,wax2,d1x0,wax0]
      ·linarith only[high.eq,high.w2,d2x0,h.q.hi,g0x0,h.bi,ie,cm,uv,wax1,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,wax1,wax2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,lm,d0x1,d2x0,ay,ie]
      ·rcases step53 k (106) with d3x0|d3x0
       ·linarith only[h.q.he.2,cm,ya,lm,d3x0,g0x0,h.bi,d2x0,high.eq,d0x0,ut,wax1,wax2,ie,wax0]
       ·linarith only[h.q.he.1,hg,d0x1,d1x0,h.q.hc,h.bi,high.eq,d3x0,d0x0,ut,wax1,wax2,wax0]
     ·exfalso;linarith only[d1x0,high.w2,d0x1,ie,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
      ·rcases step53 k (106) with d3x0|d3x0
       ·linarith only[h.q.he.2,d3x0,lm,high.eq,g0x0,h.bi,cm,ya,d2x0,d0x0,ut,wax1,wax2,ie,wax0]
       ·linarith only[d3x0,high.eq,ie,d0x1,wax0,h.q.hc,h.bi,d1x0,d0x0,ut,wax1,wax2,h.q.hi,hg]
     ·exfalso;linarith only[d0x1,d1x0,high.w2,ie,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,lm,ie,high.eq,g0x0,h.bi,cm,high.w2,av,h.q.hL,y7,uv,wax0]
    ·linarith only[ge8,ie,lm,h.q.hi,high.eq,g0x0,h.bi,cm,high.w2,av,h.q.hL,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.bi,ie,h.so,av,h.q.hL,y,g0x0]
   ·linarith only[h.so,h.q.hv.1,av,g0x1,high.eq,h.q.he.1,h.bi,g0x0,ie,un,d0x1,y,d0x0]
   ·linarith only[d0x0,h.q.hi,lm,g0x1,high.eq,ie,h.bi,g0x0,high.w2,av,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.bi,ie,h.so,av,h.q.hL,y,g0x0]
   ·linarith only[g0x1,h.q.hv.1,av,h.q.he.1,high.eq,high.w2,h.bi,ie,h.q.ha,h.so,d0x1,y,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.bi,cm,high.w2,av,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.bi,ie,h.so,av,h.q.hL,y,g0x0]
theorem JoinG73p128x338skipfirst:MixRules62 .skip 128 ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.so,h.q.hc,h.bi,h.q.hv.1,ezr,d1x0,z0x0,z0x1,z0x3,ez,d0x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hv.2,re,uk,h.q.hc,h.so,h.q.hv.1,z0x0,d2x0,z0x1,z0x3]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[z0x0,d3x0,d2x0,ezr,h.q.hc,h.bi,d4x0,re,z0x1,z0x3]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[z0x0,d6x0,d3x0,h.q.hc,h.bi,d2x0,d5x0,d4x0,z0x1,z0x3]
         ·linarith only[d6x0,z0x0,erz,ez,h.q.hc,h.bi,h.q.hv.1,ue,z0x1,z0x3]
        ·linarith only[z0x0,ezr,ez,h.q.hc,h.bi,h.q.hv.1,h.so,d5x0,z0x1,z0x3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[d3x4,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hv.2,re,h.q.hc,h.so,h.q.hv.1,z0x0,uk,z0x1,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[z0x0,d2x0,ezr,h.q.hc,h.bi,d3x0,d1x0,re,z0x1,z0x3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x1,z0x0,d4x0,d2x0,h.q.hc,h.bi,ay,ez,d0x0,ut,z0x1,z0x3,erz,d3x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[d1x0,d5x0,z0x0,h.q.hc,h.bi,d2x0,d3x0,d0x0,ut,z0x1,z0x3]
        ·linarith only[z0x0,erz,d5x0,h.q.hc,h.bi,ez,h.q.hv.1,ue,z0x1,z0x3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d0x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,uv,z0x1,z0x3,d2x1]
   ·linarith only[h.so,d0x1,ez,z0x0,h.q.hc,h.bi,d0x0,d0x2,ut,z0x1,z0x3,erz,ezr]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,erz,d0x0,h.so,z0x1,z0x3,ezr,d0x1]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,erz,d0x0,h.so,z0x1,z0x3,ezr,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,erz,h.q.he.1,d0x0,ut,z0x1,z0x3,h.so,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,h.so,h.q.he.1,erz,d0x0,ut,z0x1,z0x3,d0x1]
  ·linarith only[ez,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ezr,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ezr,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,ezr,h.q.hL,z0x1,h.q.hv.1,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.bi,kz,uk,h.q.hL,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[uk,d0x0,ie,h.q.hi,h.so,h.q.hc,h.bi,h.q.hv.2,h.q.hL,z0x1,h.q.hK,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.ha,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,av,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hc,h.bi,ie,d0x0,uv,h.q.hL,z0x1,h.q.hv.1,hg]
   ·rcases splitGap53 h.q.hp (by decide) (70) with d1x0|d1x0
    ·rcases step53 r (140) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,z0x0,h.so,h.q.ha,h.q.hv.2,h.b0,d0x0,d2x0,hg]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[cm,z0x0,d2x0,h.q.hv.2,d3x0,d4x0,h.bi,h.so,d5x0,h.q.hL,z0x1,d1x0]
        ·exfalso;linarith only[hg,z0x0,h.q.hv.2,d5x2,h.so,h.b0,h.q.hv.1,d0x0,h.q.he.2,d1x0]
       ·exfalso;linarith only[gr,d1x0,h.q.he.2,d4x0]
       ·exfalso;linarith only[gr,h.q.he.2,d1x0,d4x0]
       ·exfalso;linarith only[gr,h.q.he.2,d1x0,d4x0]
      ·exfalso;linarith only[hg,z0x0,h.q.he.2,d1x0,d3x3,d3x1,d0x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[cm,z0x0,h.so,ie,d1x0,d2x0,h.bi,h.q.hi,h.q.he.1,h.q.hL,z0x1,d3x0]
      ·linarith only[hg,z0x0,ie,d3x2,h.so,h.q.hc,h.bi,h.q.he.1,d0x0,uv,h.q.hL,z0x1,h.q.hv.1]
     ·linarith only[h.q.hv.1,z0x0,d2x1,h.q.ha,d0x0,ie,h.bi,h.so,h.q.he.1,av,h.q.hL,z0x1,d2x0]
     ·linarith only[d2x1,h.q.he.1,h.so,h.q.ha,d0x0,z0x0,h.bi,ie,h.q.hv.1,av,h.q.hL,z0x1,d2x0]
     ·linarith only[z0x0,h.q.he.1,h.so,h.q.ha,d2x1,d0x0,h.bi,ie,h.q.hv.1,av,h.q.hL,z0x1,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,her,gr,h.bi,h.q.he.1,h.q.hi,h.q.hc,d0x1,z0x2,um,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,uv,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,h.q.hL,z0x1,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.bi,ie,h.q.hv.1,av,wax0,wax1,lmu,hg]
    ·linarith only[h.so,hk,d0x0,h.q.hc,h.bi,ie,uv,wax0,wax1,lmu,h.q.hv.1,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.bi,ie,h.q.hv.1,av,wax3,wax0,hg,wax1]
    ·linarith only[h.so,hk,d0x0,h.q.hc,h.bi,ie,uv,wax3,wax0,hg,h.q.hv.1,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.bi,ie,h.q.hv.1,av,hg,d0x0,lmu,wax3]
    ·linarith only[h.so,hk,wax0,h.q.hc,h.bi,ie,uv,hg,d0x0,lmu,h.q.hv.1,wax3]
   ·linarith only[h.bi,h.q.hr,re,ur,ie,g0x0,h.q.hi,h.so,hk,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hv.1,h.bi,ie,cm,av,y,hL,lmu,g0x0]
   ·linarith only[h.so,hk,ue,d0x0,ie,h.bi,h.q.he.1,cm,y,h.q.hr,lmu,h.q.hi,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,av,un,la,h.so,h.q.hc,ie,h.q.hv.1,hg,high.eq,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exfalso;linarith only[d1x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
     ·linarith only[high.eq,la,av,h.q.hv.1,h.q.hc,h.q.hv.2,d1x0,hg,d0x0,un,h.q.hL,wax1,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[d2x0,d1x0,d3x0]
       ·rcases step53 k (70) with d4x0|d4x0
        ·linarith only[d1x0,d4x0,d0x0,g0x0,cm,h.so,h.q.hv.1,h.b0,h.q.hL,wax1,ie,wax0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[d0x0,d5x0,h.bi,g0x0,cm,d4x0,d1x0,h.q.hL,wax1,h.q.he.1,wax0]
         ·exfalso;linarith only[d5x4,d2x0]
      ·linarith only[d0x0,high.eq,h.q.hi,d2x0,g0x0,h.bi,wax0,ie,h.q.he.1,h.q.hL,wax1,d1x0,cm]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[ay,d2x1,d3x0]
       ·rcases step53 r (116) with d4x0|d4x0
        ·exfalso;linarith only[h.so,wax0,d2x1,h.q.hv.1,ie,h.b0,high.eq,hg,d0x0,d4x0]
        ·linarith only[d4x0,ie,d1x0,h.so,wax0,g0x0,h.bi,high.eq,cm,h.q.hL,wax1,h.q.hi,d2x1]
      ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d2x2,hg,h.q.hv.1,wax0]
     ·linarith only[hg,h.so,high.eq,d1x2,uv,h.q.hc,h.bi,wax0,h.q.he.1,ie,h.q.hv.1,h.q.hL,wax1]
   ·linarith only[h.bi,high.eq,h.so,h.q.he.1,h.q.hv.1,h.q.hc,ie,hg,av,un,wax1,wax3,wax0]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.so,d0x0,h.q.ha,high.eq,h.q.hc,h.q.he.2,hg,ie,av,h.q.hL,wax2,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.b0,ie,d0x0,h.q.hv.1,d3x0,h.so,wax0]
        ·linarith only[d4x0,d2x0,g0x0,h.bi,cm,d0x0,h.so,d1x0,h.q.hL,wax2,h.q.hv.2,wax0]
       ·linarith only[h.q.he.1,d0x0,d1x0,g0x0,h.bi,d2x0,cm,d3x0,h.q.hL,wax2,wax0]
      ·linarith only[ie,high.eq,h.q.hi,h.so,d2x1,h.q.hc,d2x0,h.bi,hg,d1x0,h.q.hL,wax2,wax0]
     ·rcases step53 r (91) with d2x0|d2x0
      ·linarith only[high.eq,h.so,d1x2,h.q.hv.1,h.q.hc,d2x0,ie,hg,h.bi,um,h.q.hL,wax2,wax0]
      ·linarith only[d2x0,h.so,uv,g0x0,cm,ie,h.q.he.1,h.bi,d1x0,h.q.hL,wax2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
         ·rcases step53 r (86) with d5x0|d5x0
          ·exfalso;linarith only[hg,h.q.hv.2,ie,d0x0,av,d5x0,lm,h.q.hv.1,d3x0]
          ·linarith only[h.q.hv.2,cm,d4x0,high.w5,d5x0,g0x0,h.bi,um,h.q.hL,y7,d2x0,wax0]
         ·linarith only[cm,uv,high.w5,g0x0,h.bi,ie,d0x0,d4x0,h.q.hi,d3x0,h.q.hL,y7,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,hg,high.w2,d4x0,h.bi,lm,h.q.hv.1,av,h.q.hL,y7,wax0]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (138) with d6x0|d6x0
           ·linarith only[d6x0,cm,high.eq,ie,d4x0,g0x0,h.bi,lm,h.q.he.2,d5x0,h.q.hL,y7,wax0]
           ·linarith only[d6x0,h.q.he.1,eq7,cm,g0x0,h.bi,d2x0,d4x0,d5x0,h.q.hL,y7]
          ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
           ·rcases step53 r (86) with d7x0|d7x0
            ·exfalso;linarith only[hg,d5x2,d4x0,h.q.hv.1,ie,lm,d7x0]
            ·linarith only[d2x0,cm,h.q.hv.2,d7x0,d6x0,g0x0,h.bi,high.eq,lm,um,h.q.hL,y7,wax0]
           ·linarith only[d6x0,cm,high.w5,h.q.hi,g0x0,h.bi,ie,d2x0,um,h.q.hL,y7,wax0]
       ·exfalso;linarith only[d2x4,d0x0]
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·linarith only[lm,h.q.hv.2,d0x1,av,h.q.hc,h.bi,hg,h.q.he.2,un,h.q.hL,y7,d1x0,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[d0x1,d2x0,cm,h.q.he.1,g0x0,h.bi,high.eq,d0x0,ut,h.q.hL,y7,d1x0,wax0]
       ·linarith only[ie,high.w2,cm,d2x0,g0x0,h.bi,h.q.hi,high.eq,uv,h.q.hL,y7,d2x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,h.q.hL,y7,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
       ·rcases step53 k (138) with d3x0|d3x0
        ·linarith only[h.q.he.2,ya,high.eq,lm,g0x0,h.bi,d3x0,cm,d2x0,d0x0,ut,h.q.hL,y7,ie,wax0]
        ·linarith only[h.q.he.1,hg,d0x1,h.q.hc,h.bi,high.eq,d3x0,d0x0,ut,h.q.hL,y7,d1x0,eq7]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
       ·rcases step53 k (138) with d3x0|d3x0
        ·linarith only[h.q.he.2,cm,d3x0,lm,g0x0,h.bi,high.eq,ya,d2x0,d0x0,ut,h.q.hL,y7,ie,wax0]
        ·linarith only[high.eq,ie,d0x1,d3x0,h.q.hc,h.bi,eq7,d1x0,d0x0,ut,h.q.hL,y7,h.q.hi,hg]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·linarith only[ge8,ie,lm,h.q.hi,high.eq,g0x0,h.bi,cm,high.w2,av,h.q.hL,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.bi,ie,h.so,av,h.q.hL,y,g0x0]
   ·linarith only[h.so,h.q.hv.1,av,g0x1,high.eq,h.q.he.1,h.bi,g0x0,ie,un,d0x1,y,d0x0]
   ·linarith only[d0x0,h.q.hi,lm,g0x1,high.eq,ie,h.bi,g0x0,high.w2,av,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.bi,ie,h.so,av,h.q.hL,y,g0x0]
   ·linarith only[g0x1,h.q.hv.1,av,h.q.he.1,high.eq,high.w2,h.bi,ie,h.q.ha,h.so,d0x1,y,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.bi,cm,high.w2,av,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.bi,ie,h.so,un,h.q.hL,y,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
