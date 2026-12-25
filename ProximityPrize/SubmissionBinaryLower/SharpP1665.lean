
 
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpP1665:Rules53 .p 16 ⟨100000060,50593396,-47508511,18257455,21093296,-10649369,-11692563,3050144,2558962,0,0,11059955,-11660496,312948,1364796,197704,934717⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.he.1
  have K:=h.oddLimit
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hr
  have R:=h.pay.floor
  have S:=h.q.hi
  have U:=h.so
  have V:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,K,M,ur,ue,yn,ezr,erz,l,x,y]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,K,ur,ue,yn,cm,ezr,erz,l,x,qz,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.limit,K,M,ur,yn,lev,erz,az,t,y,s0x]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,K,M,ut,yn,ay,lev,erz,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,K,M,ut,yn,lev,erz,az,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,K,M,ut,yn,lev,erz,az,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,K,M,ut,yn,lev,erz,az,t,y]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.pay.pole.1,M,ut,ay,lev,erz,az,t,y,s1x,s2x1,s2x7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.limit,K,M,ur,yn,lev,erz,az,t,y,s1x]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,K,M,ut,yn,erz,az,t,y,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.limit,K,M,ur,yn,lev,erz,az,t,y,s1x]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,K,M,ut,yn,lev,erz,az,t,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,K,ur,yn,ezr,erz,t,qz,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.limit,K,M,ur,yn,lev,erz,az,t,y,s0x]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,K,M,ut,yn,ay,lev,erz,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,K,M,ur,yn,lev,erz,az,t,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,M,ut,ue,yn,lev,ezr,kwz,t,x,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,K,ur,ue,yn,ezr,kwz,t,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,M,ut,yn,lev,ez,ezr,kwz,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,M,ut,ue,yn,lev,ezr,kwz,t,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.q.hi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.q.hK,h.bi,h.so,h.pay.pole.1,h.limit,M,un,uv,ue,yn,lev,her,y,s0x]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,M,av,ur,ue,yn,ef,her,y,s0x]
  ·have cut0:G≤16 ∨ 32≤G:=by have := h.hg; rw[lev] at this; omega
   rcases cut0 with cut0|cut0
   ·have cut1:k≤6 ∨ 7≤k:=by omega
    rcases cut1 with cut1|cut1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,M,ut,ur,yn,cm,lev,gr,her,t,y,cut1]
    ·have cut2:v≤0 ∨ 1≤v:=by omega
     rcases cut2 with cut2|cut2
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,M,ut,yn,cm,lev,gr,her,j,y,cut0,cut1,cut2]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,ie,M,ut,yn,cm,lev,gr,her,j,y,cut0,cut2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,M,ut,uv,av,ay,cm,lev,gr,her,j,y,cut0]
  ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,M,ut,uv,av,ue,ay,cm,lev,ef,gr,her,t,l,y]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,hw,M,uv,yn,cm,lev,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,hg,hs,J,ut,ue,yn,lev,lmu,xmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hs,J,ut,ue,yn,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,hs,J,ut,av,ue,yn,cm,lev,xmu,t,l,y,s0x]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hs,J,ut,ue,yn,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,hs,J,av,ur,ue,yn,cm,rv,lmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hs,J,ut,ue,yn,lev,rv,lmu,xmu,t,y,s0x]
   ·linarith only[h.q.hi,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,h.limit,hs,J,ur,ue,yn,cm,lev,rv,g,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,hg,hs,J,ut,ue,yn,lev,g,y,s0x]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hs,hL,J,ut,ue,yn,lev,rv,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.ha
  have M:=h.q.hX
  have N:=h.q.hc
  have Q:=h.b0
  have R:=h.q.hv.1
  have S:=h.so
  have U:=h.bi
  have V:=h.q.hs
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,lm,la,hw,t,l,x,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lm,la,t,x,y]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,yn,la,t,l,y]
   ·have cut0:e≤0 ∨ 1≤e:=by omega
    rcases cut0 with cut0|cut0
    ·have cut1:r-e≤14 ∨ 16≤r-e:=by have := h.q.hp; omega
     rcases cut1 with cut1|cut1
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,y,cut1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,y,cut1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,y,cut0]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,high.hi,high.eq,J,ut,av,yn,lev,lm,la,t,l,x,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (12) with s1x|s1x
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,yn,la,t,l,x,y]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,lev,lm,la,t,l,x,y,s1x]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,ay,lev,lm,la,t,l,x,y,s0x2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pole.1,high.hi,J,ut,yn,lev,lm,la,t,l,x,y,s0x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pole.1,high.hi,J,ut,yn,lev,lm,la,t,l,x,y,s0x1]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·have cut0:r-e≤10 ∨ 12≤r-e:=by have := h.q.hp; omega
     rcases cut0 with cut0|cut0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,x,y,cut0]
     ·have cut1:a-a%2≤0 ∨ 2≤a-a%2:=by omega
      rcases cut1 with cut1|cut1
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.src,high.eq,J,ut,ay,cm,lev,g,t,x,y,cut0,cut1]
      ·have cut2:e≤0 ∨ 1≤e:=by omega
       rcases cut2 with cut2|cut2
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.eq,J,ut,ya,cm,lev,t,x,y,cut0,cut1,cut2]
       ·have cut3:v≤0 ∨ 1≤v:=by omega
        rcases cut3 with cut3|cut3
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,J,ut,ya,cm,lev,t,x,y,cut0,cut1,cut2,cut3]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,ya,lev,t,x,y,cut0,cut1,cut3]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,lev,lm,la,t,x,y,s0x]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,cm,lev,lm,la,t,x,y,s2x]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,J,ut,yn,ay,lev,lm,la,t,x,y,s0x,s1x]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,yn,ay,cm,lev,lm,la,g,t,l,y]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,high.w2,high.w5,J,ut,av,ay,cm,lev,lm,la,g,t,y,s0x]
     ·have cut0:v≤0 ∨ 1≤v:=by omega
      rcases cut0 with cut0|cut0
      ·have cut1:r-e≤10 ∨ 12≤r-e:=by have := h.q.hp; omega
       rcases cut1 with cut1|cut1
       ·have cut2:i≤0 ∨ 1≤ i:=by omega
        rcases cut2 with cut2|cut2
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,lm,t,y,s0x2,cut1,cut2]
        ·linarith only[h.q.hL,h.q.hX,h.q.ha,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,yn,cm,lev,lm,g,t,y,s0x2,cut2]
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,J,ut,ay,cm,lev,g,t,y,s0x1,s0x2,cut0,cut1]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,yn,ay,cm,lev,g,t,y,s0x2,cut0]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·have cut0:e≤0 ∨ 1≤e:=by omega
       rcases cut0 with cut0|cut0
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,yn,ay,cm,lev,g,t,y,s0x1,cut0]
       ·have cut1:r-e≤8 ∨ 10≤r-e:=by have := h.q.hp; omega
        rcases cut1 with cut1|cut1
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,high.w2,high.w5,J,av,yn,cm,lev,lm,g,t,y,cut1]
        ·have cut2:a%2≤0 ∨ 1≤a%2:=by omega
         rcases cut2 with cut2|cut2
         ·have cut3:a-a%2≤0 ∨ 2≤a-a%2:=by omega
          rcases cut3 with cut3|cut3
          ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.eq,J,ut,cm,lev,lm,g,t,y,s1x,cut0,cut1,cut2,cut3]
          ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,ya,cm,lev,lm,g,t,y,s1x,cut0,cut3]
         ·have cut3:r-e≤10 ∨ 12≤r-e:=by have := h.q.hp; omega
          rcases cut3 with cut3|cut3
          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.eq,J,ut,yn,cm,lev,lm,g,t,y,s1x,cut2,cut3]
          ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,ay,cm,lev,g,t,y,s1x,cut0,cut3]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,ay,cm,lev,g,t,y,s1x,s1x1]
     ·have cut0:v≤0 ∨ 1≤v:=by omega
      rcases cut0 with cut0|cut0
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.src,high.eq,high.w2,J,ut,ay,cm,lev,lm,g,t,y,s0x1,cut0]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,ay,cm,lev,g,t,y,s0x1,s0x2,cut0]
     ·have cut0:v≤0 ∨ 1≤v:=by omega
      rcases cut0 with cut0|cut0
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.src,high.eq,high.w2,J,ut,ay,cm,lev,lm,g,t,y,s0x1,cut0]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,ay,cm,lev,g,t,y,s0x1,s0x2,cut0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,av,yn,cm,lev,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   have cut0:r-e≤20 ∨ 22≤r-e:=by have := h.q.hp; omega
   rcases cut0 with cut0|cut0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,high.eq,high.w2,J,av,yn,lev,lm,la,g,cg,y,cut0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,lev,lm,la,g,cg,y,cut0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.eq,J,ut,yn,lm,la,g,cg,y,s0x]
   ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,ay,lev,lm,la,g,cg,y,s0x,s0x2,s0x3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,yn,ay,lev,lm,la,g,cg,y,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,high.hw,high.w2,J,ut,yn,ay,cm,lm,la,hw,cg,y]
