import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem ym63_skip {H t L xT yW:ℤ} (hh:16≤H) (w:Main (TSpec62 .skip) H t L xT yW)
  (eq:4*t=6*H):False:=by
 norm_num[Main,TSpec62,skipSpec] at w
 omega
theorem debitG32wide13skip:MixRules62 .skip 32 ⟨268846890662,268846890662,-111523993048,63348389186,141460315768,-204808703853,-67039273259,0,20877788987,137769430834,3726167684,19046221685,-53047618145,0,0,6206305947,3825411168⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·have rk:b-i≤k:=by
    have h1:=h.q.hv
    have h2:=h.q.hr
    have h3:=h.bi
    have h4:=h.so
    clear * - t h1 h2 h3 h4
    omega
   linarith only[h.q.hr,A,h.q.hv.1,h.q.hi,h.q.hc,h.pay.pos,x,y,t,erz,ue,ut]
  ·rcases h.zeros63 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.he.1,y,h.q.hr,h.q.ha,t,lev,h.q.hX,pp1,ezr,erz,h.q.hv.1,h.pay.floor,h.q.hc,h.pay.pos]
   ·linarith only[h.limit,h.so,pp0,h.q.hv.2,h.q.hv.1,y,t,h.q.hX,h.b0,um,rb,pp1,h.q.hc,lev,h.q.he.2]
   ·linarith only[y,h.q.hv.1,h.b0,h.limit,h.q.hX,t,ut,erz,h.so,pp3,h.q.hc,h.q.hi,pp0,h.q.he.1,lev]
   ·linarith only[re,y,ut,pp0,h.q.hc,h.q.hr,h.q.hi,h.q.hX,h.q.hv.1,erz,pp3,t,h.limit,lev]
   ·linarith only[erz,t,h.q.ha,pp0,h.q.hv.1,y,az,h.q.hv.2,ut,pp3,h.q.hX,h.q.he.1,h.q.hc,lev]
   ·linarith only[h.limit,h.q.hc,t,erz,A,ezr,h.pay.common63,h.q.hv.1,pp3,y,ut,h.q.hX,h.q.hi,lev]
   ·linarith only[h.q.hc,re,h.q.hi,t,h.q.hX,h.limit,y,h.pay.common63,pp3,pp0,h.q.hv.1,ut,erz,lev]
  ·linarith only[rb,t,h.q.hv.2,h.q.he.1,az,h.pay.floor,h.q.hc,y,h.q.hX,ezr,ut,h.q.hv.1,erz,lev]
  ·linarith only[t,h.pay.pos,um,erz,h.q.hc,h.q.hv.2,y,h.q.he.2,h.q.hv.1,h.q.hX,rb,h.q.hr,lev]
  ·linarith only[h.b0,um,h.q.hX,t,h.q.hc,A,h.so,h.q.he.2,h.pay.pos,h.q.hi,kwz,y,h.q.hv.1,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,hi,y⟩|⟨t,hi,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[hg,h.pay.pos,h.q.hX,h.q.he.2,um,h.so,h.q.hc,h.q.hK,h.q.hv.2,h.q.hi,y,h.b0,s0,A,lev]
   ·linarith only[h.q.hc,t,h.q.he.2,h.q.hv.1,h.pay.pos,h.so,hg,h.q.hX,um,h.b0,A,h.q.hi,y,h.q.ha,s0,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,um,h.q.hc,h.q.hv.1,h.pay.pos,hg,t,h.b0,s0,h.so,h.q.he.2,h.q.hX,y,A,lev]
   ·linarith only[h.q.hi,t,h.b0,h.q.he.2,h.q.hX,h.q.hv.1,h.q.ha,h.pay.pos,y,A,h.so,s0,hg,um,h.q.hc,lev]
  ·rcases hf with s0|s0
   ·linarith only[hg,t,A,h.q.hv.1,h.pay.pos,h.so,y,h.q.hX,um,h.q.he.2,h.b0,h.q.hi,s0,h.q.hc,lev]
   ·linarith only[h.q.hX,h.pay.pos,h.q.hv.1,h.q.hi,h.q.ha,h.q.hc,h.q.he.2,A,s0,h.so,h.b0,um,gr,lev,hg,y]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,h.q.hc,h.q.ha,um,y,hg,t,h.q.hv.2,h.q.hX,A,h.pay.floor,s0,h.q.he.2,hw,lev]
   ·linarith only[t,um,hw,y,h.q.he.2,hg,gr,h.q.hX,A,h.q.ha,h.q.hc,h.pay.floor,h.q.hv.2,h.q.hi,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,h.q.ha,y,h.q.hi,h.q.he.2,h.q.hX,hg,h.q.hc,t,hw,s0,um,A,h.pay.floor,lev]
   ·linarith only[hg,A,h.q.hv.2,h.q.hX,h.q.hc,h.q.he.2,gr,h.q.ha,h.pay.floor,t,y,um,h.q.hi,hw,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[h.q.hi,hk,h.q.ha,h.pay.pos,y,t,xmu,hg,s0,h.so,um,h.q.hv.1,h.b0,h.q.hc,h.q.he.2,A,lev]
    ·linarith only[hg,s0,h.q.hv.1,h.so,hk,um,t,h.q.hi,xmu,A,h.b0,h.pay.pos,h.q.he.2,h.q.hc,y,lev]
   ·rcases nu with s0|s0
    ·linarith only[um,s0,hk,h.q.hi,y,h.b0,xmu,h.q.hc,h.q.ha,A,h.so,hg,t,h.q.he.2,h.pay.pos,lev,h.q.hv.1]
    ·linarith only[h.b0,hk,h.q.he.2,um,h.q.hv.1,h.q.hi,xmu,A,t,s0,h.pay.pos,h.q.hc,hg,h.so,y,lev]
   ·rcases nu with s0|s0
    ·linarith only[y,h.q.he.2,t,h.q.hc,h.pay.pos,h.q.hi,hg,h.q.hv.1,h.b0,um,s0,A,h.so,hk,h.q.ha,xmu,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.so,h.q.hi,xmu,h.q.hv.1,hg,A,h.q.he.2,s0,y,h.b0,t,h.q.hc,hk,um,h.pay.pos,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[xmu,h.q.hi,s15,A,s0,h.so,s1,t,h.b0,h.q.he.2,h.pay.pos,h.q.hc,hg,hk,y,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[h.q.hi,h.q.hr,ut,re,h.b0,hk,y,x,h.q.hc,h.so,g,h.q.hv.1,uk,h.pay.pos,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[y,h.pay.pos,h.so,g,A,x,h.q.hc,s07,hk,h.q.he.2,h.q.hi,s0,s05,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[cm,ut,g,h.q.hi,h.pay.pos,ur,h.q.ha,s0,hk,xmu,y,h.q.hv.1,av,h.so,h.b0,h.q.he.2,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[h.so,h.q.he.2,h.pay.pos,y,s0,s1,um,h.q.hv.1,h.q.hi,h.b0,xmu,g,cm,hk,A,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[xmu,s21,A,h.pay.pos,y,g,h.q.hv.1,re,h.so,hk,h.q.hi,s0,h.b0,h.q.hr,um,lev]
     ·linarith only[A,s0,h.pay.pos,y,re,cm,hk,xmu,um,h.q.hi,h.q.hr,h.b0,s2,h.q.hv.1,h.so,lev]
     ·linarith only[h.b0,s0,um,y,h.q.hr,hk,h.pay.pos,re,s2,xmu,A,h.so,h.q.hi,h.q.hv.1,s21,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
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
   ·linarith only[t,h.b0,hg,high.eq,h.q.hv.2,h.so,hw,h.q.hv.1,h.q.ha,lev]
   ·linarith only[hw,h.q.hv.1,high.eq,h.so,hg,t,h.q.hv.2,h.q.ha,h.b0,lev]
   ·linarith only[h.q.ha,y,um,hw,h.q.hX,hg,h.q.hv.1,h.b0,t,h.q.he.2,A,high.eq,h.so,h.q.hc,h.pay.pos,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[h.q.he.2,h.so,lev,h.q.hX,y,t,av,pp0,h.q.hc,high.eq,la,h.q.hi,h.b0,hg,h.pay.pos,h.q.hv.1]
    ·linarith only[pp0,high.eq,h.pay.pos,h.q.ha,h.so,ut,h.q.hX,t,h.q.hv.1,h.b0,h.q.hc,hg,la,h.q.hi,lev,y]
    ·linarith only[h.q.hv.2,high.eq,h.q.hv.1,hg,h.q.he.2,pp2,t,hw,h.so,h.b0,lev]
    ·linarith only[h.b0,high.eq,h.q.hv.1,t,hw,h.so,pp1,h.q.he.1,h.q.hv.2,hg,lev]
    ·linarith only[h.b0,hg,h.q.hv.2,hw,high.eq,h.so,t,h.q.he.1,h.q.hv.1,pp1,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[lev,h.q.he.2,h.q.hc,h.so,la,hg,h.q.hi,x,h.b0,h.pay.pos,t,pp0,y,high.eq,av,h.q.hv.1]
    ·linarith only[h.q.hv.1,x,la,h.q.ha,high.eq,h.q.hc,pp0,y,hg,t,h.so,h.b0,ut,h.pay.pos,h.q.hi,lev]
    ·linarith only[y,h.so,h.q.hv.1,um,pp2,h.q.hv.2,h.q.hX,h.q.he.2,hg,h.b0,h.q.hc,t,h.pay.floor,high.eq,A,lev]
    ·linarith only[high.eq,h.q.hv.1,h.so,h.q.he.2,A,t,h.q.hX,h.q.hc,h.b0,ie,um,y,pp3,hg,pp1,lev]
    ·linarith only[h.q.hv.1,h.so,ie,pp3,y,pp1,um,t,hg,A,h.q.hX,h.b0,high.eq,h.q.he.2,h.q.hc,lev]
   ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
    ·linarith only[pp0,h.q.he.2,y,t,h.so,x,high.eq,h.b0,hg,lev,h.q.hv.1,h.q.hi,h.q.hc,la,av,h.pay.pos]
    ·linarith only[pp0,ut,high.eq,t,la,h.q.hc,x,h.so,y,h.q.ha,h.b0,h.pay.pos,h.q.hv.1,lev,h.q.hi,hg]
    ·linarith only[pp2,hg,h.q.he.2,h.pay.pos,x,y,h.q.hc,h.b0,A,t,high.eq,h.q.hi,um,h.q.hv.1,h.so,lev]
    ·linarith only[h.q.hv.2,h.q.he.1,high.eq,um,hg,pp3,y,A,h.b0,h.q.hv.1,x,h.so,h.q.hc,pp1,lev,t]
    ·linarith only[pp3,pp1,x,h.q.he.1,h.q.hc,h.so,um,y,h.b0,t,h.q.hv.2,A,hg,high.eq,h.q.hv.1,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact (ym63_skip h.q.hH (mainY g) t).elim
    ·have s06:1≤e:=by have:=D;omega
     exact (ym63_skip h.q.hH (mainY g) t).elim
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[h.q.hv.1,ie,lev,h.pay.floor,g,pp1,h.q.hc,h.q.hX,high.w2,high.eq,lm,y7,t,h.q.hv.2,av]
     ·linarith only[high.eq,h.q.hc,g,h.q.hX,y7,ut,t,high.w5,pp0,h.q.he.2,high.w2,pp3,h.q.hv.1,h.q.hi,lev]
     ·linarith only[h.q.hi,h.so,h.q.hv.2,h.q.hX,lm,y7,h.b0,ut,high.eq,g,t,pp0,h.q.he.2,pp3,h.q.hc,lev]
     ·linarith only[h.q.hv.1,h.q.hc,g,pp3,h.q.hv.2,h.q.he.1,lm,t,y,high.eq,A,lev,pp1,um,h.q.hX]
     ·linarith only[h.q.hX,um,pp1,lm,h.q.hc,y,pp3,g,high.eq,h.q.hv.1,t,h.q.he.1,A,h.q.hv.2,lev]
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[y,high.eq,g,av,h.q.hX,ge8,h.pay.pos,lm,h.q.hi,h.q.he.1,pp1,lev,h.q.hc,h.q.ha,h.q.hv.2]
     ·linarith only[g,pp3,high.w2,y,high.w5,high.eq,ge8,ut,h.q.hi,h.q.hv.1,h.q.he.2,h.q.hc,h.q.hX,pp0,lev]
     ·linarith only[h.q.he.2,y,h.b0,um,h.q.hX,h.q.hc,lm,pp3,A,ge8,h.so,h.q.hv.2,high.eq,h.q.hi,g,lev]
     ·linarith only[lm,high.eq,g,um,h.q.ha,h.q.hv.1,pp3,ge8,h.q.hX,h.q.hv.2,h.q.he.1,y,h.q.hc,A,lev]
     ·linarith only[um,h.q.ha,pp3,h.q.hX,lm,A,h.q.he.1,h.q.hc,ge8,y,h.q.hv.2,high.eq,h.q.hv.1,g,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.so,A,um,h.b0,h.q.hi,h.q.hv.1,cg,high.eq,h.q.he.2,high.w2,g,y,h.pay.pos,h.q.ha,h.q.hX,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[la,h.q.hi,h.q.ha,y,h.q.hX,h.q.hv.1,h.q.he.2,ut,h.b0,h.pay.pos,av,high.eq,g,lm,cm,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.he.2,h.q.hX,h.pay.pos,y,h.q.hv.1,h.q.hi,cm,h.so,ut,high.eq,av,h.q.ha,high.w2,h.b0,lev,cg]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
