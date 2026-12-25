
 
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpP64r1214:Rules53 .p 64 ⟨100000060,100000060,60,40,120,47865897,-20,4,5,-155683440,0,1200000090,1684750,10,0,0,0⟩:=by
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
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
  ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pole.1,D,K,ur,yn]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ut,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pole.1,h.limit,M,ut,ay,lev,az,t,s1x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.he.1,h.q.hs,h.pay.pole.1,h.limit,M,ut,ay,lev,az,t,s1x,s2x,s2x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pole.1,h.limit,M,ut,ay,lev,az,t,s1x]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pole.1,K,ur,yn]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ut,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ut,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ut,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ut,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ut,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ut,yn]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pole.1,K,ur,yn]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0x|s0x
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,K,M,ur,yn]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,M,ue,yn,lev]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,M,ue,yn,lev]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pole.1,hg,M,un,ue,yn,lev,t,j]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hK,h.pay.pole.1,hg,M,um,ue,yn,lev,t]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,M,um,yn,lev]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,ue,yn,lev]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,ue,yn,lev]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,ue,yn,lev]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,ue,yn,lev]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,ue,yn,lev]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,ue,yn,lev]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,ue,yn,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,um,ay,lev]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,h.limit,hg,J,um,ay,lev]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,high.w5,J,ue,yn,cm,lm,hw,t,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (12) with s1x|s1x
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.pay.pole.1,high.hi,high.w5,J,ut,yn,lev,hw,t,s1x]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,high.hi,high.w5,J,ut,ay,lev,lm,hw,t,s0x1,s0x2]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,high.hi,high.w5,J,ut,ay,lev,lm,hw,t,s0x1,s0x2]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,high.w5,J,ue,yn,cm,lm,hw,t,s1x]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,high.w5,J,ue,yn,cm,lm,hw,t,s1x]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,hw,t,s0x]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,high.w5,J,ue,yn,cm,lm,hw,t,s0x]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,t,s1x,s1x1]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,high.hi,high.w5,J,ut,ay,lev,lm,hw,t,s0x1,s0x2]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pole.1,high.hi,high.w5,J,ut,ay,lev,lm,hw,t,s0x1,s0x2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.hi,high.w5,J,ue,yn,lev,lm,hw,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,high.w5,J,ue,yn,lev,lm,hw,g,cg]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,high.w5,J,ue,yn,lev,lm,hw,g,cg]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.w5,J,ue,yn,lev,lm,hw,g,cg,s0x]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.pay.pole.1,high.w5,J,ue,yn,lev,lm,hw,g,cg,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.pay.pole.1,high.w5,J,ue,yn,lev,lm,hw,g,cg]
