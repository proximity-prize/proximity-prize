import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpF128r54:Rules53 .f 128 ⟨100000060,100000060,-325990484,74604368,176002397,-11398629,-25395692,4,1200000005,280551429,4559468,75303392,-122830477,10,7657281,1510528,2922329⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.oddLimit
  have J:=h.cz
  have K:=h.bi
  have M:=h.q.hr
  have N:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,J,yn,ezr,erz,kz,l,x,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,J,ut,av,yn,lev,erz,az,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,J,yn,rb,lev,ezr,erz,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,h.limit,J,ut,ay,lev,erz,az,t,y,s0x2,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,J,ut,yn,lev,ezr,erz,t,y,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,J,ut,yn,lev,erz,t,y,s0x2,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,J,ut,yn,rb,lev,ezr,t,y,s0x3,s1x]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,J,yn,lev,ezr,erz,t,y,s0x3,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·rcases step53 w (-1) with s4x|s4x
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,J,yn,rb,lev,ezr,t,y,s0x3,s1x,s2x]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,J,yn,rb,lev,ezr,t,y,s0x3,s1x,s2x]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,J,yn,rb,lev,ezr,erz,t,y,s0x3,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,h.limit,J,yn,rb,lev,ezr,erz,t,y,s0x3,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,J,ut,yn,lev,ezr,erz,t,y,s0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,J,yn,lev,ezr,erz,t,y,s0x2,s0x3,s1x]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,J,ut,yn,lev,ezr,erz,t,y,s0x3]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hs,h.pay.pos,h.pay.pole.1,J,ut,uk,yn,lev,ez,kz,kwz,y,low]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hs,h.pay.pos,h.pay.pole.1,J,ut,uk,yn,lev,ez,kz,kwz,y,low]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hi
  have J:=h.q.hL
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,ie,av,yn,lev,t,y,x]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.limit,hg,ie,ut,av,ay,lev,her,lf,t,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ie,ut,av,yn,lev,gr,her,t,y]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ie,ut,av,yn,lev,gr,her,lf,y,a1,l]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.cz,h.pay.floor,ie,hw,ut,av,yn,lev,ef,gr,her,lf,y,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hi
  have N:=h.b0
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,ie,hs,J,av,yn,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,hg,ie,hk,J,ut,av,ur,ay,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,hg,ie,hk,hs,J,ut,av,yn,rb,lev,xmu,t,l,y,s0x]
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,hg,ie,hk,J,ut,av,ur,ay,rb,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,hg,ie,hk,hs,J,ut,av,yn,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,ie,hk,J,ut,av,yn,lev,lmu,xmu,t,y,s0x]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.pay.pos,h.pay.pole.1,ie,hk,J,ut,ur,yn,cm,rb,lev,rv,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[h.q.hc,h.q.hr,h.q.ha,h.q.hs,h.pay.pos,ie,hk,hs,hL,hX,J,ut,av,yn,rb,lev,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[h.q.hc,h.q.hs,h.pay.pos,h.limit,ie,hk,J,ut,av,yn,cm,rb,lev,rv,lmu,xmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.pay.pos,h.limit,ie,hk,J,ut,av,yn,cm,rb,lev,rv,xmu,g,y,s0x,s1x]
     ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.pay.pos,h.limit,ie,hk,hL,hX,J,ut,av,yn,rb,lev,rv,g,y,s0x,s2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.q.hs,h.pay.pos,h.limit,hg,ie,hk,hX,J,ut,av,yn,rb,lev,rv,y,s0x,s2x1]
     ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.pay.pos,h.limit,ie,hk,J,ut,av,yn,cm,rb,lev,rv,lmu,xmu,y,s0x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.1
  have D:=h.q.hi
  have F:=h.pay.pole.1
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hc
  have M:=h.q.ha
  have N:=h.b0
  have Q:=h.so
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
   ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,J,av,yn,lev,lb,t,l,x,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,J,av,yn,lev,lb,t,x,y]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,high.w2,J,av,yn,lev,t,l,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,J,ut,yn,t,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,high.w2,J,av,yn,cm,lm,t,l,x,y]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.src,high.w2,J,ut,yn,cm,lev,lm,t,x,y,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.src,high.w2,J,ut,yn,cm,lev,lm,t,x,y,s2x]
      ·have cut0:r-e ≤ 88 ∨ 90 ≤ r-e :=by have := h.q.hp; omega
       rcases cut0 with cut0x0|cut0x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,J,ut,yn,lev,t,x,y,cut0x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,J,ut,av,yn,cm,lev,t,x,y,cut0x0]
     ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,high.hi,high.src,high.eq,J,av,yn,lev,lm,t,x,y,s1x,s3x]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,J,ut,yn,lev,t,x,y,s1x,s3x1]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.w2,J,ut,av,yn,lev,lm,t,x,y,s3x1,s3x2,s3x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,J,ut,yn,lev,lm,t,x,y,s1x]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,J,ut,yn,lev,lm,t,x,y,s1x]
      ·have s2x6:1≤e:=by have:=D;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[h.q.hc,h.q.hL,h.pay.pos,h.pay.pole.1,high.src,high.w2,J,ut,yn,cm,lev,lm,t,x,y,s1x,s2x1,s2x3,s3x]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,high.w2,J,av,yn,lev,t,x,y,s1x,s2x1,s2x3]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,high.src,high.w2,high.w5,J,ut,av,yn,cm,lev,lm,t,l,y,s0x1]
    ·have cut0:r-e ≤ 84 ∨ 86 ≤ r-e :=by have := h.q.hp; omega
     rcases cut0 with cut0x0|cut0x0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.pay.pole.1,high.src,high.eq,high.w2,J,av,yn,cm,lev,t,l,y,s0x1,s0x3,cut0x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.pay.pole.1,high.src,high.eq,high.w2,J,ut,yn,cm,lev,t,l,y,s0x1,s0x3,cut0x0]
    ·rcases h.vCases with cut0x0|⟨cut0x0,cut0x1,cut0x2,cut0x3,cut0x4,cut0x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.pay.pole.1,high.src,high.w2,high.w5,J,ut,ay,cm,lev,lm,t,l,y,s0x1,s0x3,cut0x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.pay.pole.1,h.pay.floor,high.w2,high.w5,J,ut,ay,cm,lev,lm,t,l,y,s0x1,s0x3,cut0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.pay.pole.1,high.src,high.w2,high.w5,J,ut,yn,cm,lev,lm,t,l,y,s0x3,s0x4]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.pay.pole.1,high.src,high.w2,high.w5,J,ut,yn,cm,lev,lm,t,l,y,s0x3,s0x4]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.src,high.w2,high.w5,J,ut,yn,cm,lev,lm,t,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.src,high.w2,high.w5,J,ut,yn,cm,lev,lm,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.src,high.eq,J,ut,av,yn,lev,lm,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.q.hs,h.pay.pos,h.limit,high.hi,high.src,high.w2,J,ut,av,uk,yn,lev,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.src,high.eq,J,ut,av,yn,cm,lev,lm,lb,cg,y]
