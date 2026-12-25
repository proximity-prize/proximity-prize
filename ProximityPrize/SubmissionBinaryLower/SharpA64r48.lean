import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpA64r48:Rules53 .a 64 ⟨100000060,100000060,-110615796,33596294,57807613,57807533,-20,4,32954495,0,1662974,28903836,-54801337,15903480,3494083,355477,2650578⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.oddLimit
  have J:=h.q.hi
  have K:=h.cz
  have M:=h.q.he.1
  have N:=h.bi
  have Q:=h.so
  have R:=h.zeros60
  have S:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,I,K,ur,yn,ezr,kz,l,x,y]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,I,ur,yn,rb,lev,ezr,kz,t,l,x,qz,y]
  ·rcases R with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pos,h.limit,K,av,yn,rb,lev,erz,az,t,y,s0x,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,K,av,yn,rb,lev,ezr,erz,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pos,h.limit,K,ut,av,yn,rb,lev,erz,t,y,s0x2,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pole.1,h.limit,I,K,av,yn,rb,lev,ezr,erz,t,y,s0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,K,ut,av,yn,lev,erz,t,y,s0x2,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,K,yn,rb,lev,ezr,erz,t,y,s0x3,s1x]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pos,h.limit,K,yn,rb,lev,ezr,erz,t,y,s0x3,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·rcases step53 w (-1) with s4x|s4x
       ·have cut0:k ≤ 17 ∨ 18 ≤ k :=by omega
        rcases cut0 with cut0x0|cut0x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pole.1,h.limit,I,K,yn,lev,ezr,t,y,s0x3,s1x,s2x,cut0x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.pay.pole.1,h.limit,I,K,ur,yn,lev,ezr,t,y,s0x3,s1x,s2x,cut0x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pole.1,h.limit,I,K,yn,lev,ezr,t,y,s0x3,s1x,s2x,s4x]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,K,yn,rb,lev,ezr,erz,t,y,s0x3,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.pay.pole.1,h.limit,K,ut,ay,lev,ezr,erz,t,y,s0x3,s1x,s2x1,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,K,yn,rb,lev,ezr,erz,t,y,s0x3,s1x]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pos,h.limit,K,av,yn,rb,lev,erz,t,y,s0x3,s1x,s1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pole.1,h.limit,I,K,un,yn,lev,ezr,erz,t,y,s0x3,s1x]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.limit,av,yn,rb,lev,erz,kz,t,qz,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,h.limit,K,av,yn,rb,lev,erz,az,t,y]
  ·rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,av,yn,lev,kz,kwz,t,x,y,s0x]
   ·rcases h.neg hz with s1x|⟨s1x,s1x1⟩
    ·rcases R with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,K,ut,uv,av,uk,ay,lev,kz,kwz,t,x,y,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,av,yn,lev,kz,kwz,t,x,y,s1x]
      ·obtain ⟨s3x6,s3x7,s3x8,_⟩:=hz.hv s3x
       linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,yn,lev,kz,kwz,t,x,y,s1x,s3x1,s3x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,av,yn,lev,kz,kwz,t,x,y,s2x1,s2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,av,yn,lev,kz,kwz,t,x,y,s2x1,s2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,av,yn,lev,kz,kwz,t,x,y,s2x1,s2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,K,ut,av,yn,rb,lev,kz,kwz,t,x,y,s2x1,s2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,K,ut,av,yn,rb,lev,kz,kwz,t,x,y,s2x1,s2x3]
    ·rcases R with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.floor,K,ut,av,uk,ay,lev,kz,kwz,t,x,y,s1x1,s2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,av,yn,lev,kz,kwz,t,x,y,s1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,yn,lev,kz,kwz,t,x,y,s1x1,s2x1,s2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,yn,lev,kz,kwz,t,x,y,s1x1,s2x1,s2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.pole.1,h.pay.floor,K,ut,yn,lev,kz,kwz,t,x,y,s1x1,s2x1,s2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hs,h.pay.floor,K,ut,yn,rb,lev,kz,kwz,t,x,y,s1x1,s2x1,s2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hs,h.pay.pos,h.pay.floor,K,ut,yn,rb,lev,kz,t,x,y,s1x1,s2x1,s2x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.pay.pos,h.pay.pole.1,h.limit,ut,av,yn,rb,lev,ezr,kz,kwz,t,qz,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,K,ut,yn,rb,lev,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.ha
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.b0,h.so,h.pay.floor,hg,ie,Q,ut,uv,av,uk,yn,lev,her,lf,y,s0x]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,ie,Q,av,yn,lev,t,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,hg,ie,Q,ut,av,ur,ay,lev,her,lf,t,y,s0x]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,ie,Q,av,yn,lev,gr,her,j,y,s0x]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,h.pay.floor,ie,Q,ut,av,yn,lev,gr,her,lf,t,l,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,h.pay.floor,ie,Q,ut,av,yn,lev,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hi
  have J:=h.b0
  have K:=h.q.ha
  have N:=h.so
  have Q:=h.cz
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=I;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pole.1,h.pay.floor,hg,ie,hs,Q,av,yn,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,hg,ie,hk,Q,ut,av,ur,ay,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pole.1,h.pay.floor,hg,ie,hs,Q,av,yn,rb,lev,xmu,t,l,y,s0x]
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,hg,ie,hk,Q,ut,av,ur,ay,rb,lev,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,ie,hs,Q,av,yn,cm,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,hg,ie,hk,Q,ut,av,ur,ay,rb,lev,lmu,xmu,t,y,s0x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,hk,Q,ur,yn,cm,rb,lev,rv,g,l,x,y]
    ·have s0x6:1≤e:=by have:=I;omega
     have s0x7:=hv s0x
     linarith only[h.q.hs,h.b0,h.so,h.pay.pos,ie,hk,Q,ut,av,ur,ay,cm,rb,lev,rv,g,l,x,y,s0x6]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,hs,hL,Q,av,yn,cm,rb,lev,lmu,xmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,ie,hk,Q,ut,av,ur,ay,cm,rb,lev,lmu,xmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[h.q.hs,h.b0,h.so,h.pay.pos,ie,hk,Q,ut,av,ur,ay,cm,rb,lev,rv,xmu,g,y,s0x,s1x,s2x]
     ·linarith only[h.q.hs,h.b0,h.so,h.pay.pos,ie,hk,hL,hX,Q,ut,av,ur,ay,rb,lev,rv,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,hk,Q,ut,ur,yn,rb,lev,rv,xmu,y,s0x,s1x,s2x,s2x1]
      ·have s3x6:1≤e:=by have:=I;omega
       have s3x7:=hv s3x
       linarith only[h.q.hs,h.b0,h.so,h.pay.pos,ie,hk,Q,ut,av,ur,ay,rb,lev,rv,xmu,y,s0x,s1x,s2x,s2x1,s3x6]
     ·linarith only[h.q.hs,h.b0,h.so,h.pay.pos,ie,hk,hL,hX,Q,ut,av,ur,ay,cm,rb,lev,rv,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hc
  have J:=h.pay.floor
  have K:=h.q.hL
  have M:=h.q.he.2
  have N:=h.q.ha
  have Q:=h.b0
  have R:=h.bi
  have S:=h.vCases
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
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,F,av,yn,lev,lb,t,l,x,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,F,av,yn,lev,t,x,y]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.src,high.eq,F,av,yn,lev,t,l,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,high.w2,F,av,yn,lev,lm,y]
   ·linarith only[h.q.he.1,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,high.eq,high.w2,F,ut,av,yn,cm,lev,lm,lb,t,l,x,y]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,F,ut,yn,cm,lev,lm,t,x,y,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·have cut0:r-e ≤ 44 ∨ 46 ≤ r-e :=by have := h.q.hp; omega
      rcases cut0 with cut0x0|cut0x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,F,ut,yn,lev,t,x,y,s1x,cut0x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,F,ut,av,yn,cm,lev,g,t,x,y,cut0x0]
     ·rcases S with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.pay.pos,high.hi,high.eq,high.w2,F,av,yn,lev,lm,la,t,x,y,s1x,s3x,s3x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,F,ut,av,yn,lev,lm,la,t,x,y,s1x]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,F,ut,av,yn,lev,lm,la,t,x,y,s3x2,s3x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,F,ut,av,yn,lev,lm,t,x,y,s1x,s3x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,F,ut,av,yn,lev,lm,t,x,y,s1x,s3x1]
      ·have s2x6:1≤e:=by have:=D;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,F,ut,yn,cm,lev,lm,t,x,y,s1x,s2x1,s3x]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,F,ut,av,yn,lev,la,t,x,y,s1x,s2x1]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.pay.pos,h.pay.floor,high.w2,high.w5,F,av,yn,cm,lev,lm,g,t,l,y,s0x,s0x1]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.pay.pole.1,high.eq,high.w2,high.w5,F,ut,yn,cm,lev,g,t,l,y,s0x1,s0x3]
     ·have s1x6:1≤e:=by have:=D;omega
      linarith only[h.q.hX,h.pay.pole.1,h.pay.floor,high.w2,high.w5,F,ut,yn,cm,lev,lm,g,t,l,y,s0x3,s1x1,s1x3,s1x6]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases step53 i 0 with s2x|s2x
      ·rcases splitGap53 h.q.hp (by decide) (10) with s3x|s3x
       ·linarith only[h.q.hX,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,high.w2,high.w5,F,ut,yn,cm,lev,lm,t,l,y,s0x1,s0x3,s3x]
       ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.pay.pole.1,high.w2,high.w5,F,ut,yn,cm,lev,lm,la,g,t,l,y,s0x1,s0x3]
      ·linarith only[h.q.hX,h.b0,h.so,h.pay.pole.1,high.w2,high.w5,F,ut,yn,cm,lev,lm,la,g,t,l,y,s0x1,s0x3,s2x]
     ·have s1x6:1≤e:=by have:=D;omega
      linarith only[h.q.hX,h.q.hi,h.b0,h.pay.pole.1,high.w2,high.w5,F,ut,yn,cm,lev,lm,la,g,t,l,y,s0x3,s1x1,s1x6]
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.pay.pole.1,high.src,high.w2,high.w5,F,ut,yn,cm,lev,lm,g,t,l,y,s0x3,s0x4]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.pay.pole.1,high.w2,high.w5,F,ut,yn,cm,lev,lm,g,t,l,y,s0x3,s0x4]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,F,ut,yn,cm,lev,lm,g,t,y]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,F,ut,av,yn,cm,lev,lm,lb,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,high.w2,F,ut,av,yn,lev,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,high.w2,F,ut,av,yn,lev,lb,hw,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.src,high.eq,high.w2,F,ut,av,yn,cm,lev,lb,cg,y]
