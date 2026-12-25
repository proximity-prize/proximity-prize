import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlySkipTall65:MixRules62 .skip 16 ⟨100000060,100000060,-92847464,34930601,42566575,-31073214,-29164667,4550591,7960315,0,0,2150407,-16003237,10,1122025,3739098,33105⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,ur,ue,yn,erz,kwz,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,h.limit,ur,yn,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ur,yn,erz,kwz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,ur,yn,erz,kwz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ezr,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,ef,gr,her,z0x0,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,av,ue,yn,ay,cm,ef,gr,her,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,ef,gr,her,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,ue,yn,cm,ef,gr,her,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.limit,un,uv,ue,yn,cm,ef,gr,her,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,hg,hX,av,ue,yn,xmu,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ue,yn,rv,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,xmu,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ue,yn,rv,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,av,ue,yn,lmu,xmu,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,hg,ut,ue,yn,rv,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hX,un,ue,yn,cm,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,hs,hL,hX,av,ue,yn,cm,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hs,ut,ue,yn,cm,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.w2,high.w5,ut,ay,hw,lm,la,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.w2,high.w5,ut,ay,hw,lm,la,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,yn,lm,la,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,yn,la,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,ut,yn,ay,cm,la,wax0,wax1,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,yn,la,wax0,wax1,wax2,wax3,d0x0]
    ·rcases step53 w (19) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,yn,la,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,ut,yn,cm,la,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0]
   ·rcases step53 r (10) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.hi,high.eq,ut,yn,lm,wax0,wax1,wax2,d0x0]
    ·rcases step53 w (21) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,high.hi,high.eq,ut,yn,la,wax0,wax1,wax2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,high.eq,av,yn,cm,la,wax0,wax1,wax2,d0x0,d1x0,d3x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.src,ut,yn,cm,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.src,high.eq,ut,ay,cm,g0x0,wax0,wax1,wax2,d2x0,d3x1,d3x3]
     ·rcases step53 k (9) with d2x0|d2x0
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,cm,g0x0,wax0,wax1,wax2,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,cm,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,ut,yn,ay,cm,g0x0,wax0,wax1,wax2,d1x0,d3x0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,high.w2,high.w5,ut,av,ay,cm,lm,la,g0x0,wax0,y7,d1x0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,av,yn,cm,la,g0x0,wax0,y7,d1x2,d3x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,av,yn,cm,la,g0x0,wax0,y7,d1x2]
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,av,yn,cm,la,g0x0,wax0,y7,d1x2]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,yn,ay,cm,la,g0x0,wax0,y7]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,yn,ay,cm,la,g0x0,wax0,y7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lm,la,g0x0,wax0,y7,d1x2]
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,high.w5,ut,cm,lm,la,g0x0,wax0,y7,d1x2,d2x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lm,la,g0x0,wax0,y7,d1x2]
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.w2,high.w5,ut,cm,lm,la,g0x0,wax0,y7,d1x2,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,yn,ay,cm,la,g0x0,wax0,y7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,ay,cm,lm,la,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,lm,la,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,ut,yn,lm,la,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,ue,ay,hw,lm,la,g0x1,y,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,ay,lm,la,g0x0,g0x1,y,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,ut,yn,ay,lm,la,g0x0,g0x1,y,d0x3,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,ue,ay,hw,lm,la,g0x1,y,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,yn,ay,lm,la,g0x0,g0x1,y,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.w2,high.w5,ut,ue,ay,cm,hw,lm,la,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
