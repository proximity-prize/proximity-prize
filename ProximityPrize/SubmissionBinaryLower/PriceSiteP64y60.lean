import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rP64y60p0 {P:ℤ} (hp:64≤P):Rules53 .p P ⟨1522509477,1418182333,-1331568027,365537066,734463174,-448078999,-324069446,0,78425916,38284520,20000000,166435599,-321265385,50933720,8352131,15967409,39992794⟩:=by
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
  have N:=h.q.hv.2
  have Q:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.so,B,A,ur,ue,yn,D,M,ezr,erz,kz,l,x,y,K]
  ·linarith only[lev,h.so,B,A,uk,ur,ue,yn,D,cm,rb,erz,kz,l,x,qz,y,K]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,Q,h.q.hr,J,B,ur,D,M,F,I,ezr,erz,az,ar,t,y,s0x,s0x1]
   ·linarith only[lev,Q,h.q.hr,J,B,A,ur,D,rb,M,F,I,ezr,erz,ar,t,y,s0x1]
   ·linarith only[lev,Q,N,J,B,ut,D,M,F,I,ezr,erz,az,ar,t,y,s0x2,s0x3]
   ·linarith only[lev,Q,J,B,A,ur,yn,D,rb,M,F,I,ezr,erz,ar,t,y,K,s0x3]
   ·linarith only[lev,Q,h.q.hr,J,B,ut,D,M,F,I,ezr,erz,az,ar,t,y,s0x2,s0x3]
   ·linarith only[lev,h.q.hi,Q,N,A,un,D,rb,M,F,I,ez,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,Q,N,J,B,A,uv,D,rb,M,F,I,ezr,erz,ar,t,y,s0x3]
  ·linarith only[lev,h.so,B,A,uk,ur,ue,yn,D,cm,rb,F,I,erz,kz,qz,y,K]
  ·linarith only[lev,Q,h.q.hv.1,N,J,um,ut,D,rb,M,F,I,ezr,erz,az,ar,t,y]
  ·linarith only[lev,h.q.he.2,h.so,B,A,uv,av,uk,ue,D,h.pay.floor,M,F,kz,kwz,t,x,y]
  ·linarith only[lev,h.so,B,A,uk,ur,ue,D,cm,rb,F,I,erz,kz,t,qz,y]
  ·linarith only[lev,h.q.hi,Q,h.q.he.2,B,ut,uv,uk,D,M,F,I,ez,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.pay.floor
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.hc
  have K:=h.b0
  have M:=h.cz
  have N:=h.q.ha
  have Q:=h.q.hL
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,K,h.q.hK,N,h.q.he.2,R,B,A,uv,ue,cm,D,M,Q,F,her,lf,y,s0x]
   ·linarith only[lev,I,K,N,R,B,A,uv,uk,J,D,M,Q,F,ef,gr,her,y,s0x]
  ·linarith only[lev,I,K,N,R,B,A,uv,J,cm,D,M,Q,F,ef,gr,her,j,y]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,K,R,B,A,uv,uk,J,M,F,hg,ie,ef,her,lf,l,y,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,I,K,R,B,ut,uv,av,J,M,F,ie,ef,gr,her,l,y,s0x,s1x]
    ·have s1x6:1≤e:=by have:=I;omega
     linarith only[lev,I,K,h.q.he.2,R,B,ut,uv,av,J,M,F,hg,her,t,l,y,s0x,s1x1]
  ·linarith only[lev,I,K,N,A,uv,J,cm,D,M,Q,F,ie,hw,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.pay.floor
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,h.q.hi,Q,N,D,J,B,A,av,uk,ue,F,K,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,Q,D,J,B,A,uv,ue,F,rb,K,hg,hs,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,Q,N,D,J,B,A,uv,av,ue,F,I,K,hg,hs,xmu,t,l,y,s0x]
    ·linarith only[lev,Q,N,D,J,B,A,uv,ue,F,I,K,hg,hs,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,Q,N,D,J,B,A,uv,ue,cm,rb,K,hs,rv,lmu,xmu,x,y,g,s0x]
    ·linarith only[lev,Q,D,J,B,A,uv,ue,cm,rb,K,hs,rv,lmu,xmu,t,y,g,s0x]
   ·linarith only[lev,h.q.hi,Q,h.q.hK,J,B,A,uk,ue,cm,rb,K,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,N,D,h.q.hs,J,B,A,um,uv,F,I,rb,K,h.q.hL,h.q.hX,hg,hs,y,s0x]
   ·linarith only[lev,Q,D,J,B,A,uv,ue,F,rb,K,hs,rv,hX,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.he.2
  have M:=h.b0
  have N:=h.pay.floor
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.q.hv.1
  have U:=h.bi
  have V:=h.mains60
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[lev,M,A,B,ut,uv,ue,R,N,J,hg,high.eq,lm,la,lb,y,t,l,x]
   ·linarith only[lev,F,M,Q,A,ut,av,ue,R,N,J,I,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,F,M,S,K,h.so,A,ut,av,R,J,D,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,F,M,Q,K,h.q.hs,A,ut,av,R,J,I,D,hg,high.eq,lm,la,y,t]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (24) with s1x|s1x
     ·linarith only[lev,F,M,S,Q,K,A,ut,av,R,J,hg,high.eq,la,y,t,l,x,s1x]
     ·rcases step53 k (37) with s2x|s2x
      ·linarith only[lev,F,M,S,K,h.so,A,ut,av,R,J,hg,high.eq,la,y,t,l,x,s1x,s2x]
      ·rcases splitGap53 h.q.hp (by decide) (25) with s3x|s3x
       ·linarith only[lev,F,M,S,Q,K,A,ut,av,R,J,hg,high.eq,la,y,t,l,x,s3x]
       ·linarith only[lev,F,M,S,Q,K,A,ut,av,R,J,hg,high.eq,lm,la,y,t,l,x,s3x]
    ·have s0x6:1≤e:=by have:=F;omega
     linarith only[lev,F,M,Q,K,A,um,ut,av,R,J,hg,high.eq,lm,la,y,t,l,x,s0x3]
   ·linarith only[lev,F,M,S,Q,K,A,ut,av,R,J,I,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,U,K,A,B,ut,av,cm,N,J,D,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[lev,F,U,h.q.he.1,A,ut,uv,av,cm,J,I,D,high.w2,high.w5,lm,g,y7,eq7,s0x1]
     ·linarith only[lev,U,h.q.hv.2,A,B,uv,av,cm,J,I,D,high.eq,high.w2,high.w5,g,y7,eq7,s0x2,s0x3]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,F,U,K,B,ut,uv,cm,J,I,D,high.w2,high.w5,lm,g,y7,eq7,s0x3,s1x]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[lev,F,U,K,ut,cm,J,I,D,high.w2,high.w5,lm,g,y7,eq7,s0x3,s1x,s1x1,s1x5]
     ·linarith only[lev,U,h.q.hv.2,A,B,ut,av,cm,J,I,D,high.eq,high.w2,high.w5,g,y7,eq7,s0x3,s0x4]
     ·linarith only[lev,U,A,ut,uv,av,cm,J,I,D,high.w2,high.w5,lm,la,g,y7,eq7,s0x3,s0x4]
    ·linarith only[lev,U,K,A,B,ut,av,cm,N,J,I,D,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,F,M,A,uv,av,J,I,D,high.w2,high.w5,lm,la,g,cg,y,s0x,s0x1,s1x]
    ·linarith only[lev,M,A,uv,av,ue,N,J,D,high.w2,high.w5,lm,la,g,cg,y,s0x,s0x1,s1x2]
    ·linarith only[lev,F,M,h.so,A,uv,av,J,I,D,high.w2,high.w5,lm,la,cg,y,s0x,s0x1,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,M,A,B,ut,uv,av,J,I,D,high.w2,lm,la,g,cg,y,s0x2,s0x3,s1x]
    ·linarith only[lev,M,A,B,ut,uv,av,J,D,high.eq,high.w2,lm,la,g,cg,y,s0x2,s0x3,s1x2]
    ·linarith only[lev,F,M,Q,A,B,ut,av,J,I,D,high.w2,lm,la,g,cg,y,s0x2,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,M,K,A,B,ut,av,N,J,I,D,high.w2,high.w5,lm,la,g,cg,y,s1x]
    ·linarith only[lev,F,M,K,A,B,ut,av,N,J,D,high.w2,high.w5,lm,la,g,cg,y,s1x2]
    ·linarith only[lev,F,M,K,A,B,ut,av,J,I,D,high.w2,high.w5,lm,la,g,cg,y,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,M,A,ut,uv,av,J,I,D,high.w2,lm,la,g,cg,y,s0x2,s0x3,s0x4,s1x]
    ·linarith only[lev,M,A,ut,uv,av,ue,J,D,high.w2,high.w5,lm,la,g,cg,y,s0x2,s0x4,s1x2]
    ·linarith only[lev,F,M,Q,A,ut,av,J,I,D,high.w2,high.w5,lm,la,g,cg,y,s0x2,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,F,M,Q,A,ut,av,J,I,D,high.w2,high.w5,lm,la,g,cg,y,s0x3,s1x]
    ·linarith only[lev,M,Q,A,ut,av,ue,N,J,D,high.w2,high.w5,lm,la,g,cg,y,s0x3,s1x2]
    ·linarith only[lev,F,M,Q,A,ut,av,J,I,D,high.w2,high.w5,lm,la,g,cg,y,s0x2,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,F,M,K,A,ut,uv,av,J,I,D,lm,la,g,cg,y,s0x,s0x1,s1x]
    ·linarith only[lev,F,M,A,uv,av,N,J,high.w2,high.w5,lm,la,g,cg,y,s0x,s0x1,s1x2,s1x3]
    ·linarith only[lev,F,M,A,uv,av,cm,J,I,D,high.w2,high.w5,lm,la,g,y,s0x,s0x1,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,M,A,B,ut,av,J,I,D,high.eq,high.w2,lm,la,g,cg,y,s0x2,s0x3,s1x]
    ·linarith only[lev,F,M,A,B,ut,av,J,high.eq,high.w2,lm,la,g,cg,y,s0x2,s1x,s1x2,s1x3]
    ·linarith only[lev,M,Q,A,ut,av,cm,J,I,D,high.w2,high.w5,lm,la,g,y,s0x2,s0x3,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,M,K,A,B,ut,av,N,J,I,D,high.eq,high.w2,lm,la,g,cg,y,s1x]
    ·linarith only[lev,F,M,S,Q,K,A,ut,av,J,high.eq,lm,la,g,cg,y,s1x,s1x2,s1x3]
    ·linarith only[lev,F,M,K,A,B,ut,av,cm,J,I,D,high.w2,high.w5,lm,la,g,y,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,F,M,A,ut,av,J,I,D,high.eq,high.w2,lm,la,g,cg,y,s0x3,s0x4,s1x]
    ·linarith only[lev,F,M,Q,A,ut,av,J,high.w2,high.w5,lm,la,g,cg,y,s0x2,s0x4,s1x2,s1x3]
    ·linarith only[lev,F,M,A,ut,av,cm,J,I,D,high.w2,high.w5,lm,la,g,y,s0x2,s0x4,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,F,M,A,B,ut,av,J,I,D,high.eq,high.w2,lm,la,g,cg,y,s0x3,s1x]
    ·linarith only[lev,F,M,Q,A,ut,av,J,high.w2,high.w5,lm,la,g,cg,y,s0x2,s0x3,s1x2,s1x3]
    ·linarith only[lev,F,M,Q,A,ut,av,cm,J,I,D,high.w2,high.w5,lm,la,g,y,s0x3,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,M,Q,K,A,B,uv,ue,cm,N,J,I,D,high.w2,high.w5,lm,la,cg,y]
theorem rP64y60p1 {P:ℤ} (hp:64≤P):Rules53 .p P ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.he.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.so
  have N:=h.q.hK
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,B,K,N,M,A,ue,D,Q,erz,kwz,t,l,x,y]
  ·linarith only[lev,B,K,N,F,M,A,ue,cm,Q,erz,kwz,l,x,qz,y]
  ·linarith only[lev,B,K,h.q.hv.1,h.q.he.1,A,ur,yn,ay,D,Q,I,J,erz,az,t,y,h.oddLimit]
  ·linarith only[lev,B,K,N,F,M,A,ue,D,cm,I,J,erz,kwz,qz,y]
  ·linarith only[lev,B,K,M,A,ur,ue,yn,D,Q,I,J,erz,az,ar,t,y,h.oddLimit]
  ·linarith only[lev,B,F,M,A,uv,ue,D,Q,I,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,B,K,N,F,M,A,ue,D,cm,I,J,erz,kwz,qz,y]
  ·linarith only[lev,B,K,F,M,ut,uv,uk,D,Q,I,J,ez,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hX
  have F:=h.oddLimit
  have I:=h.q.hL
  have J:=h.so
  have K:=h.cz
  have M:=h.q.hc
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,h.bi,h.q.hK,J,A,un,uv,ue,yn,cm,K,I,D,her,y,F,s0x]
   ·linarith only[lev,B,N,h.q.ha,J,A,uv,uk,ue,M,cm,K,I,D,gr,her,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,N,J,A,uv,yn,M,K,I,D,ie,ef,her,j,y,F,s0x]
   ·linarith only[lev,B,N,h.q.ha,J,A,uv,av,M,K,I,D,ef,gr,her,j,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,N,J,A,un,uv,yn,M,K,D,ef,her,t,l,y,F,s0x]
   ·linarith only[lev,B,N,h.q.ha,J,A,uv,av,cm,K,D,ie,ef,gr,her,l,y,s0x]
  ·linarith only[lev,B,h.bi,h.q.hv.2,J,A,uv,cm,K,I,D,ie,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hK
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=B;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,B,h.bi,N,D,h.q.hs,I,A,uk,ue,F,J,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,B,h.b0,D,I,A,uv,ue,F,J,hg,hs,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,B,K,N,D,re,h.q.hs,I,A,ue,F,J,hg,hs,xmu,t,l,y,s0x]
    ·linarith only[lev,B,h.b0,D,re,I,A,ue,F,J,hg,hs,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,B,K,N,re,I,A,ue,yn,cm,J,hs,rv,hX,lmu,xmu,y,g,h.oddLimit,s0x]
    ·linarith only[lev,B,h.b0,K,re,I,A,ue,F,cm,J,hs,rv,lmu,xmu,t,y,s0x]
   ·linarith only[lev,B,h.b0,I,A,un,ue,yn,cm,J,hs,rv,hL,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,B,h.bi,K,N,D,I,A,uv,ue,F,J,h.q.hL,h.q.hX,hg,hs,y,s0x]
   ·linarith only[lev,B,h.b0,K,I,A,un,ue,F,J,hs,rv,hX,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.hi
  have B:=h.q.hX
  have D:=h.q.hL
  have F:=h.cz
  have I:=h.so
  have J:=h.b0
  have K:=h.q.hv.1
  have M:=h.q.he.2
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.mains60
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[lev,A,J,h.q.ha,I,h.pay.pole.1,uv,uk,Q,F,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,A,J,h.q.hs,I,ut,uv,av,Q,F,D,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,A,J,K,M,I,ut,av,Q,F,B,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,A,J,K,h.q.hs,I,um,ut,av,Q,F,D,B,hg,high.eq,la,y,t]
   ·rcases R with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (24) with s1x|s1x
     ·linarith only[lev,A,J,K,M,I,ut,av,Q,F,hg,high.eq,la,y,t,l,x,s1x]
     ·rcases step53 k (37) with s2x|s2x
      ·linarith only[lev,A,J,K,M,I,ut,av,Q,F,hg,high.eq,la,y,t,l,x,s1x,s2x]
      ·rcases splitGap53 h.q.hp (by decide) (25) with s3x|s3x
       ·linarith only[lev,A,J,K,M,I,ut,av,Q,F,hg,high.eq,la,y,t,l,x,s3x]
       ·linarith only[lev,A,J,K,M,I,um,ut,av,Q,F,hg,high.eq,la,y,t,l,x,s3x]
    ·have s0x6:1≤e:=by have:=A;omega
     linarith only[lev,A,J,K,h.q.ha,I,h.pay.pole.1,um,Q,F,hg,high.eq,lm,la,y,t,l,x,s0x3]
   ·linarith only[lev,A,J,K,M,I,ut,av,Q,F,D,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,A,N,I,ut,uv,av,cm,F,B,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
      ·linarith only[lev,A,N,M,uv,av,cm,F,D,B,high.w2,high.w5,lm,g,y7,eq7,s0x,s1x]
      ·linarith only[lev,A,N,av,cm,F,D,B,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s1x1]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,A,N,ut,av,cm,F,D,B,high.eq,high.w2,lm,g,y7,eq7,s0x,s0x2,s1x]
      ·have s1x6:1≤e:=by have:=A;omega
       linarith only[lev,A,N,ut,av,cm,F,D,B,high.eq,high.w2,high.w5,g,y7,eq7,s0x2,s1x1,s1x6]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,A,N,ut,av,cm,F,D,B,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s1x]
      ·have s1x6:1≤e:=by have:=A;omega
       linarith only[lev,A,N,M,ut,cm,F,D,B,high.eq,high.w2,high.w5,g,y7,eq7,s1x,s1x1,s1x5]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,A,N,ut,cm,F,D,B,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s0x1,s1x]
      ·have s1x6:1≤e:=by have:=A;omega
       linarith only[lev,A,N,ut,cm,F,D,B,high.w2,high.w5,g,y7,eq7,s0x2,s1x,s1x5,s1x6]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,A,N,ut,cm,F,D,B,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s0x1,s1x]
      ·have s1x6:1≤e:=by have:=A;omega
       linarith only[lev,A,N,ut,cm,F,D,B,high.w2,high.w5,g,y7,eq7,s0x2,s1x,s1x5,s1x6]
    ·linarith only[lev,A,N,h.q.he.1,ut,uv,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases S high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,A,J,I,uv,av,F,D,B,high.eq,high.w2,lm,la,g,cg,y,s0x,s1x]
    ·linarith only[lev,A,J,M,I,ut,uv,av,F,B,high.eq,lm,la,g,cg,y,s1x,s1x2]
    ·linarith only[lev,A,N,I,uv,av,F,D,B,high.w2,high.w5,lm,la,g,cg,y,s0x,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,A,J,I,ut,uv,av,F,D,B,high.eq,high.w2,lm,la,g,cg,y,s1x]
    ·linarith only[lev,A,J,I,ut,uv,av,F,B,high.eq,lm,la,g,cg,y,s0x2,s1x,s1x2]
    ·linarith only[lev,A,N,I,ut,av,F,D,B,high.w2,high.w5,lm,la,g,cg,y,s0x2,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,A,J,I,ut,uv,av,F,D,B,high.eq,high.w2,lm,la,g,cg,y,s1x]
    ·linarith only[lev,A,J,I,ut,uv,av,F,B,high.eq,lm,la,g,cg,y,s0x,s1x,s1x2]
    ·linarith only[lev,A,N,I,ut,uv,av,F,D,B,high.w2,high.w5,lm,la,g,cg,y,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,A,J,I,ut,uv,av,F,D,B,high.eq,high.w2,lm,la,g,cg,y,s1x]
    ·linarith only[lev,A,J,I,ut,uv,av,F,B,high.eq,lm,la,g,cg,y,s0x2,s1x,s1x2]
    ·linarith only[lev,A,N,I,ut,av,F,D,B,high.w2,high.w5,lm,la,g,cg,y,s0x2,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,A,J,I,ut,uv,av,F,D,B,high.eq,high.w2,lm,la,g,cg,y,s1x]
    ·linarith only[lev,A,J,I,ut,uv,av,F,B,high.eq,lm,la,g,cg,y,s0x2,s1x,s1x2]
    ·linarith only[lev,A,N,I,ut,av,F,D,B,high.w2,high.w5,lm,la,g,cg,y,s0x2,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases S high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,A,J,K,I,um,ut,av,F,D,B,high.eq,lm,la,g,cg,y,s1x]
    ·rcases h.fix with s2x|⟨s2x,s2x1,s2x2⟩
     ·linarith only[lev,A,J,I,uv,av,F,high.w2,high.w5,lm,la,g,cg,y,s0x,s1x2,s1x3,s2x]
     ·linarith only[lev,A,J,M,I,av,F,high.eq,lm,la,g,cg,y,s0x,s1x,s1x2,s1x3,s2x1]
    ·linarith only[lev,A,J,I,uv,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,s0x,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,A,J,K,I,ut,av,F,D,B,high.eq,lm,la,g,cg,y,s0x,s1x]
    ·linarith only[lev,A,J,I,ut,av,F,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0x,s1x2,s1x3]
    ·linarith only[lev,A,J,I,ut,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,s0x2,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,A,J,K,I,ut,av,F,D,B,high.eq,lm,la,g,cg,y,s0x,s1x]
    ·linarith only[lev,A,J,I,ut,F,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0x,s0x1,s1x2,s1x3]
    ·linarith only[lev,A,J,I,ut,uv,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,A,J,K,I,ut,av,F,D,B,high.eq,lm,la,g,cg,y,s0x,s1x]
    ·linarith only[lev,A,J,I,ut,av,F,high.w2,high.w5,lm,la,g,cg,y,s0x1,s0x2,s1x2,s1x3]
    ·linarith only[lev,A,J,I,ut,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,s0x2,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,A,J,K,I,ut,av,F,D,B,high.eq,lm,la,g,cg,y,s0x,s1x]
    ·linarith only[lev,A,J,I,ut,av,F,high.w2,high.w5,lm,la,g,cg,y,s0x1,s0x2,s1x2,s1x3]
    ·linarith only[lev,A,J,I,ut,av,cm,F,D,B,high.w2,high.w5,lm,la,g,y,s0x2,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,A,J,h.q.hs,I,ut,uv,av,cm,F,D,B,high.w2,high.w5,lm,la,cg,y]
theorem rP64y60p2 {P:ℤ} (hp:64≤P):Rules53 .p P ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.hr
  have N:=h.bi
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,N,D,B,A,un,yn,F,Q,ezr,erz,kz,l,x,y,h.oddLimit]
  ·linarith only[lev,N,I,M,h.so,B,A,yn,F,cm,rb,ezr,erz,kz,l,x,qz,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,N,I,M,D,B,uv,yn,ay,F,Q,J,K,ezr,erz,az,t,y,s0x,s0x1]
   ·linarith only[lev,N,I,M,D,B,A,yn,ay,F,rb,Q,J,K,ezr,erz,t,y,s0x1]
   ·linarith only[lev,N,I,M,D,B,A,ut,yn,ay,F,Q,J,K,ezr,erz,t,y,s0x3]
   ·linarith only[lev,N,I,M,D,A,un,yn,ay,F,Q,J,K,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,N,I,M,D,B,A,ut,yn,F,Q,J,K,ezr,erz,t,y,s0x2,s0x3]
   ·linarith only[lev,N,M,D,A,un,yn,ay,F,rb,Q,J,K,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,N,I,M,D,A,un,ay,F,rb,Q,J,K,ezr,erz,ar,t,y,s0x3]
  ·linarith only[lev,N,I,M,D,B,A,yn,F,rb,J,K,ezr,erz,kz,t,qz,y]
  ·linarith only[lev,N,I,M,D,h.so,B,A,yn,F,rb,Q,J,K,ezr,erz,t,y]
  ·linarith only[lev,N,h.q.ha,h.q.he.2,h.so,A,ue,yn,F,h.pay.floor,Q,J,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,N,I,B,A,yn,F,rb,J,K,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,h.q.hi,N,h.q.he.2,B,ut,uv,av,yn,ay,F,Q,J,K,ez,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.pay.pos
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.he.2
  have K:=h.q.hi
  have M:=h.cz
  have N:=h.so
  have Q:=h.q.hp
  have R:=h.b0
  have S:=h.bi
  have U:=h.pay.floor
  have V:=h.oddLimit
  have W:=h.q.hL
  have y0:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,K,S,B,h.q.hK,N,A,uv,ue,yn,cm,M,W,F,her,lf,y,V,s0x]
   ·linarith only[lev,K,R,B,y0,J,N,A,uv,yn,cm,M,W,F,ef,her,lf,t,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,K,S,B,N,A,uv,yn,I,cm,M,W,F,her,lf,j,y,V,s0x]
   ·linarith only[lev,K,S,B,y0,N,A,uv,yn,I,cm,U,M,W,F,her,lf,j,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,K,S,B,N,A,uv,yn,I,cm,M,F,her,lf,t,l,y,V,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,K,S,y0,N,D,A,uv,yn,I,U,M,F,ie,ef,gr,her,l,y,s1x]
    ·have s1x6:1≤e:=by have:=K;omega
     rcases splitGap53 Q (by decide) (32) with s2x|s2x
     ·linarith only[lev,R,B,J,N,D,A,uv,yn,I,M,F,hg,t,l,y,s0x,s1x1,s1x3,s2x]
     ·rcases step53 w (65) with s3x|s3x
      ·linarith only[lev,K,S,B,N,D,A,uv,yn,I,M,F,hg,ie,t,l,y,s0x,s1x1,s2x,s3x]
      ·rcases splitGap53 Q (by decide) (33) with s4x|s4x
       ·linarith only[lev,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s1x3,s3x,s4x]
       ·rcases step53 w (67) with s5x|s5x
        ·linarith only[lev,K,S,N,D,A,un,uv,yn,I,M,F,hg,ie,t,l,y,s0x,s1x1,s4x,s5x]
        ·rcases splitGap53 Q (by decide) (34) with s6x|s6x
         ·linarith only[lev,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s1x3,s5x,s6x]
         ·rcases step53 w (69) with s7x|s7x
          ·linarith only[lev,K,S,B,N,D,A,uv,yn,I,M,F,hg,ie,t,l,y,s0x,s1x1,s6x,s7x]
          ·rcases splitGap53 Q (by decide) (35) with s8x|s8x
           ·linarith only[lev,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s1x3,s7x,s8x]
           ·rcases step53 w (71) with s9x|s9x
            ·linarith only[lev,K,S,B,N,D,A,uv,yn,I,M,F,hg,ie,t,l,y,s0x,s1x1,s8x,s9x]
            ·rcases splitGap53 Q (by decide) (36) with s10x|s10x
             ·linarith only[lev,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s1x3,s9x,s10x]
             ·rcases step53 w (73) with s11x|s11x
              ·linarith only[lev,K,S,B,N,D,A,uv,yn,I,M,F,hg,ie,t,l,y,s0x,s1x1,s10x,s11x]
              ·rcases splitGap53 Q (by decide) (37) with s12x|s12x
               ·linarith only[lev,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s1x3,s11x,s12x]
               ·rcases step53 w (75) with s13x|s13x
                ·linarith only[lev,K,S,B,N,D,A,uv,yn,I,M,F,hg,ie,t,l,y,s0x,s1x1,s12x,s13x]
                ·rcases splitGap53 Q (by decide) (38) with s14x|s14x
                 ·linarith only[lev,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s1x3,s13x,s14x]
                 ·rcases step53 w (77) with s15x|s15x
                  ·linarith only[lev,K,S,B,N,D,A,uv,yn,I,M,F,hg,ie,t,l,y,s0x,s1x1,s14x,s15x]
                  ·rcases splitGap53 Q (by decide) (39) with s16x|s16x
                   ·linarith only[lev,K,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s15x,s16x]
                   ·rcases step53 w (79) with s17x|s17x
                    ·linarith only[lev,K,S,B,N,D,A,uv,yn,I,M,F,hg,ie,t,l,y,s0x,s1x1,s16x,s17x]
                    ·rcases splitGap53 Q (by decide) (40) with s18x|s18x
                     ·linarith only[lev,R,B,J,N,D,A,un,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s17x,s18x]
                     ·rcases step53 w (81) with s19x|s19x
                      ·linarith only[lev,K,S,B,J,N,D,A,uv,yn,I,M,F,hg,t,l,y,s0x,s1x1,s18x,s19x]
                      ·rcases splitGap53 Q (by decide) (41) with s20x|s20x
                       ·linarith only[lev,K,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s19x,s20x]
                       ·rcases step53 w (83) with s21x|s21x
                        ·linarith only[lev,K,S,B,J,N,D,A,uv,yn,I,M,F,hg,t,l,y,s0x,s1x1,s20x,s21x]
                        ·rcases splitGap53 Q (by decide) (42) with s22x|s22x
                         ·linarith only[lev,K,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s21x,s22x]
                         ·rcases step53 w (85) with s23x|s23x
                          ·linarith only[lev,K,R,B,J,N,D,A,uv,yn,I,M,F,hg,t,l,y,s0x,s1x1,s22x,s23x]
                          ·rcases splitGap53 Q (by decide) (43) with s24x|s24x
                           ·linarith only[lev,K,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s23x,s24x]
                           ·rcases step53 w (87) with s25x|s25x
                            ·linarith only[lev,K,R,B,J,N,D,A,uv,yn,I,M,F,hg,t,l,y,s0x,s1x1,s24x,s25x]
                            ·rcases splitGap53 Q (by decide) (44) with s26x|s26x
                             ·linarith only[lev,K,R,B,J,N,D,A,uv,yn,I,M,F,her,t,l,y,s0x,s1x1,s25x,s26x]
                             ·linarith only[lev,K,R,B,J,N,D,A,uv,yn,I,M,F,hg,her,t,l,y,s0x,s1x1,s26x]
  ·linarith only[lev,K,S,B,y0,A,uv,yn,cm,U,M,W,F,ie,hw,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.pay.floor
  have J:=h.q.ha
  have K:=h.q.hc
  have N:=h.bi
  have Q:=h.so
  have R:=h.cz
  have S:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=S;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,N,F,J,D,Q,B,A,uv,yn,K,I,R,hg,hs,rv,lmu,xmu,t,y,s0x]
    ·linarith only[lev,N,F,J,D,Q,B,A,uv,yn,K,I,R,hg,hs,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,N,J,D,Q,B,A,uv,ue,yn,K,rb,R,hg,hs,rv,xmu,t,l,y,s0x]
    ·linarith only[lev,N,F,J,D,Q,B,A,uv,yn,K,I,R,hg,hs,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,N,J,D,Q,B,A,uv,ue,yn,cm,rb,R,hs,rv,lmu,xmu,x,y,g,s0x]
    ·linarith only[lev,N,J,D,Q,B,A,uv,ue,yn,K,cm,I,R,hs,rv,lmu,xmu,t,y,s0x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,N,F,re,Q,B,A,ut,ue,yn,cm,R,hs,rv,l,x,y,g,s0x]
    ·have s0x6:1≤e:=by have:=S;omega
     have s0x7:=hv s0x
     rcases splitGap53 h.q.hp (by decide) (0) with s1x|s1x
     ·linarith only[lev,S,N,D,Q,B,A,uv,yn,cm,R,hs,rv,l,x,y,g,s0x7,s1x]
     ·linarith only[lev,S,N,F,D,Q,B,A,uv,yn,cm,R,hs,rv,l,x,y,g,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,N,F,h.q.hK,J,D,Q,A,uv,yn,K,rb,R,h.q.hL,h.q.hX,hg,hs,y,h.limit,s0x]
   ·linarith only[lev,N,D,Q,B,A,uv,ue,yn,K,rb,R,hs,rv,hX,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.he.2
  have F:=h.cz
  have I:=h.q.hv.2
  have J:=h.q.hi
  have K:=h.q.hX
  have M:=h.q.hL
  have N:=h.bi
  have Q:=h.so
  have R:=h.b0
  have S:=h.q.hp
  have U:=h.q.hc
  have V:=h.vCases
  have W:=h.mains60
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[lev,R,I,D,Q,A,B,uv,yn,U,F,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,R,I,D,Q,A,B,uv,yn,U,F,M,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,R,I,Q,A,B,ut,uv,av,yn,U,F,K,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,R,I,Q,A,B,uv,av,yn,U,F,M,K,hg,high.eq,high.w2,lm,la,y,t]
   ·rcases V with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,R,I,Q,A,B,ut,uv,av,yn,U,F,hg,high.eq,la,y,t,l,x,s0x]
    ·have s0x6:1≤e:=by have:=J;omega
     rcases splitGap53 S (by decide) (25) with s1x|s1x
     ·linarith only[lev,R,I,Q,A,B,uv,yn,U,F,hg,high.eq,la,y,t,l,x,s0x1,s0x3,s1x]
     ·rcases step53 k (40) with s2x|s2x
      ·linarith only[lev,R,I,Q,A,B,uv,yn,U,F,hg,high.eq,la,y,t,l,x,s0x1,s0x3,s1x,s2x]
      ·rcases splitGap53 S (by decide) (26) with s3x|s3x
       ·linarith only[lev,J,R,I,A,B,uv,yn,ay,U,F,hg,ie,high.eq,la,y,t,l,x,s2x,s3x]
       ·linarith only[lev,R,I,Q,A,B,uv,yn,U,F,hg,ie,high.eq,high.w2,la,y,t,l,x,s0x1,s3x]
   ·rcases V with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,R,I,D,Q,A,ut,av,yn,U,F,M,hg,high.eq,high.w2,la,y,t,x,s0x]
    ·have s0x6:1≤e:=by have:=J;omega
     rcases splitGap53 S (by decide) (22) with s1x|s1x
     ·linarith only[lev,R,I,Q,A,B,uv,yn,U,F,M,hg,high.eq,la,y,t,x,s0x1,s0x3,s1x]
     ·rcases step53 w (84) with s2x|s2x
      ·linarith only[lev,J,R,I,Q,A,B,uv,ay,U,F,M,hg,ie,high.eq,la,y,t,x,s1x,s2x]
      ·rcases splitGap53 S (by decide) (23) with s3x|s3x
       ·linarith only[lev,R,I,D,Q,A,B,uv,yn,U,F,M,hg,high.eq,la,y,t,x,s0x3,s2x,s3x]
       ·linarith only[lev,R,I,Q,A,B,uv,yn,U,F,M,hg,ie,high.eq,high.w2,la,y,t,x,s0x1,s3x]
   ·linarith only[lev,N,D,A,B,ut,uv,ay,cm,h.pay.floor,F,K,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases W high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[lev,N,I,D,uv,yn,ay,cm,F,M,K,high.eq,high.w2,high.w5,la,g,y7,eq7,s0x,s0x1]
     ·rcases V with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·rcases splitGap53 S (by decide) (20) with s2x|s2x
       ·linarith only[lev,N,I,ut,uv,av,yn,cm,F,M,K,high.eq,high.w2,high.w5,g,y7,eq7,s0x2,s0x3,s2x]
       ·rcases step53 k (69) with s3x|s3x
        ·linarith only[lev,N,ut,yn,cm,F,M,K,high.eq,high.w2,lm,g,y7,eq7,s0x,s0x1,s0x2,s0x3,s1x,s2x,s3x]
        ·rcases splitGap53 S (by decide) (21) with s4x|s4x
         ·linarith only[lev,N,I,h.q.ha,D,B,uv,av,yn,cm,F,M,K,high.w2,g,y7,eq7,s0x2,s0x3,s3x,s4x]
         ·linarith only[lev,J,N,ut,yn,cm,F,M,K,high.eq,high.w2,lm,g,y7,eq7,s0x,s0x1,s0x2,s0x3,s1x,s4x]
      ·have s1x6:1≤e:=by have:=J;omega
       linarith only[lev,J,N,D,ut,ay,cm,F,M,K,high.eq,high.w2,g,y7,eq7,s0x2,s0x3,s1x,s1x1,s1x5]
     ·rcases V with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,N,D,ut,yn,cm,F,M,K,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s0x1,s0x3,s1x]
      ·have s1x6:1≤e:=by have:=J;omega
       linarith only[lev,J,N,D,ut,ay,cm,F,M,K,high.eq,high.w2,high.w5,g,y7,eq7,s0x3,s1x,s1x1,s1x5]
     ·linarith only[lev,N,I,A,B,uv,yn,ay,cm,F,M,K,high.eq,high.w2,high.w5,la,g,y7,eq7,s0x3]
     ·linarith only[lev,N,I,A,B,uv,yn,ay,cm,F,M,K,high.eq,high.w2,high.w5,la,g,y7,eq7,s0x3]
    ·linarith only[lev,N,D,A,B,uv,yn,ay,cm,h.pay.floor,F,M,K,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases W high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,R,D,Q,A,uv,yn,ay,F,M,K,high.eq,high.w2,lm,la,g,cg,y,s0x,s1x]
    ·linarith only[lev,R,I,D,Q,A,uv,av,yn,F,K,high.eq,high.w2,la,g,cg,y,s0x,s1x,s1x2]
    ·linarith only[lev,N,D,A,uv,av,ay,F,M,K,high.w2,high.w5,lm,la,g,cg,y,s0x,s0x1,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,R,I,Q,A,B,uv,yn,ay,F,M,K,high.eq,high.w2,la,g,cg,y,s0x2,s1x]
    ·linarith only[lev,R,I,Q,A,B,ut,uv,yn,F,K,high.eq,high.w2,la,g,cg,y,s0x2,s1x,s1x2]
    ·linarith only[lev,J,N,A,B,ut,uv,ay,F,M,K,high.eq,high.w2,la,g,cg,y,s0x2,s0x3,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,R,I,D,Q,A,B,uv,yn,F,M,K,high.eq,high.w2,lm,la,g,cg,y,s1x]
    ·linarith only[lev,R,I,D,Q,A,B,ut,uv,yn,F,K,high.eq,high.w2,la,g,cg,y,s1x,s1x2]
    ·linarith only[lev,J,N,D,Q,A,ut,uv,ay,F,M,K,high.eq,high.w2,high.w5,la,g,cg,y,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,R,I,Q,A,B,uv,yn,F,M,K,high.eq,high.w2,lm,la,g,cg,y,s0x2,s1x]
    ·linarith only[lev,R,I,Q,A,ut,av,yn,F,K,high.eq,high.w2,la,g,cg,y,s0x1,s0x2,s1x,s1x2]
    ·linarith only[lev,N,Q,A,ut,uv,ay,F,M,K,high.eq,high.w2,high.w5,la,g,cg,y,s0x2,s0x3,s1x]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[lev,R,I,Q,A,B,uv,yn,F,M,K,high.eq,high.w2,lm,la,g,cg,y,s0x2,s1x]
    ·linarith only[lev,R,I,Q,A,ut,av,yn,F,K,high.eq,high.w2,la,g,cg,y,s0x1,s0x2,s1x,s1x2]
    ·linarith only[lev,N,Q,A,ut,uv,ay,F,M,K,high.eq,high.w2,high.w5,la,g,cg,y,s0x2,s0x3,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases W high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,R,I,D,Q,A,uv,av,yn,F,M,K,high.eq,high.w2,la,g,cg,y,s0x,s1x]
    ·linarith only[lev,R,D,Q,A,uv,av,ay,F,high.eq,high.w2,lm,la,cg,y,s0x,s0x1,s1x,s1x2,s1x3]
    ·linarith only[lev,R,D,Q,A,uv,ay,cm,F,M,K,high.w2,high.w5,lm,la,g,y,s0x,s0x1,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,R,I,Q,A,B,ut,uv,yn,F,M,K,high.eq,high.w2,la,g,cg,y,s0x2,s1x]
    ·rcases V with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·linarith only[lev,J,R,Q,A,ut,uv,av,yn,F,high.eq,high.w2,la,cg,y,s0x2,s1x,s1x2,s1x3,s2x]
     ·have s2x6:1≤e:=by have:=J;omega
      rcases splitGap53 S (by decide) (64) with s3x|s3x
      ·linarith only[lev,J,N,D,A,ut,yn,cm,F,high.eq,high.w2,la,y,s1x,s1x2,s1x3,s2x,s2x3,s2x5,s3x]
      ·rcases step53 k (131) with s4x|s4x
       ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s3x,s4x]
       ·rcases splitGap53 S (by decide) (65) with s5x|s5x
        ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s4x,s5x]
        ·rcases step53 k (133) with s6x|s6x
         ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s5x,s6x]
         ·rcases splitGap53 S (by decide) (66) with s7x|s7x
          ·linarith only[lev,J,N,D,A,B,ut,uv,av,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s6x,s7x]
          ·rcases step53 k (135) with s8x|s8x
           ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s7x,s8x]
           ·rcases splitGap53 S (by decide) (67) with s9x|s9x
            ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s8x,s9x]
            ·rcases step53 k (137) with s10x|s10x
             ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s9x,s10x]
             ·rcases splitGap53 S (by decide) (68) with s11x|s11x
              ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s10x,s11x]
              ·rcases step53 k (139) with s12x|s12x
               ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s11x,s12x]
               ·rcases splitGap53 S (by decide) (69) with s13x|s13x
                ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s12x,s13x]
                ·rcases step53 k (141) with s14x|s14x
                 ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s13x,s14x]
                 ·rcases splitGap53 S (by decide) (70) with s15x|s15x
                  ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s14x,s15x]
                  ·rcases step53 k (143) with s16x|s16x
                   ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s15x,s16x]
                   ·rcases splitGap53 S (by decide) (71) with s17x|s17x
                    ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s16x,s17x]
                    ·rcases step53 k (145) with s18x|s18x
                     ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s17x,s18x]
                     ·rcases splitGap53 S (by decide) (72) with s19x|s19x
                      ·linarith only[lev,J,N,D,A,B,ut,uv,av,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s18x,s19x]
                      ·rcases step53 k (147) with s20x|s20x
                       ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s19x,s20x]
                       ·rcases splitGap53 S (by decide) (73) with s21x|s21x
                        ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s20x,s21x]
                        ·rcases step53 k (149) with s22x|s22x
                         ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s21x,s22x]
                         ·rcases splitGap53 S (by decide) (74) with s23x|s23x
                          ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s22x,s23x]
                          ·rcases step53 k (151) with s24x|s24x
                           ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s23x,s24x]
                           ·rcases splitGap53 S (by decide) (75) with s25x|s25x
                            ·linarith only[lev,J,N,D,A,B,ut,uv,av,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s24x,s25x]
                            ·rcases step53 k (153) with s26x|s26x
                             ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s25x,s26x]
                             ·rcases splitGap53 S (by decide) (76) with s27x|s27x
                              ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s26x,s27x]
                              ·rcases step53 k (155) with s28x|s28x
                               ·linarith only[lev,J,N,A,ut,ay,cm,F,high.eq,high.w2,la,g,y,s1x,s1x2,s1x3,s2x1,s2x3,s2x5,s27x,s28x]
                               ·rcases splitGap53 S (by decide) (77) with s29x|s29x
                                ·linarith only[lev,J,N,D,A,B,ut,uv,yn,F,high.eq,high.w2,la,cg,y,s1x,s1x2,s1x3,s2x1,s28x,s29x]
                                ·linarith only[lev,J,N,D,A,ut,ay,cm,F,high.eq,high.w2,g,y,s1x,s1x2,s1x3,s2x,s2x1,s2x3,s2x5,s29x]
    ·linarith only[lev,J,Q,A,B,ut,uv,yn,cm,F,M,K,high.eq,high.w2,la,g,y,s0x2,s0x3,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,R,I,D,Q,A,B,ut,uv,yn,F,M,K,high.eq,high.w2,la,g,cg,y,s1x]
    ·rcases V with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·linarith only[lev,R,D,Q,A,ut,uv,av,yn,ay,F,high.w2,lm,la,cg,y,s1x,s1x2,s1x3,s2x]
     ·have s2x6:1≤e:=by have:=J;omega
      linarith only[lev,J,N,D,A,ut,ay,cm,F,high.eq,high.w2,la,y,s0x2,s1x,s1x2,s1x3,s2x1,s2x3,s2x5]
    ·linarith only[lev,J,N,D,Q,A,B,uv,ay,cm,F,M,K,high.w2,high.w5,lm,la,g,y,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,R,I,Q,A,ut,av,yn,F,M,K,high.eq,high.w2,la,g,cg,y,s0x1,s0x2,s1x]
    ·linarith only[lev,Q,A,ut,uv,av,yn,ay,F,high.eq,high.w2,la,cg,y,s0x1,s0x2,s0x3,s1x,s1x2,s1x3]
    ·linarith only[lev,Q,A,ut,uv,yn,ay,cm,F,M,K,high.eq,high.w2,lm,la,g,y,s0x2,s0x3,s1x]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[lev,R,I,Q,A,ut,av,yn,F,M,K,high.eq,high.w2,la,g,cg,y,s0x1,s0x2,s1x]
    ·linarith only[lev,Q,A,ut,uv,av,yn,ay,F,high.eq,high.w2,la,cg,y,s0x1,s0x2,s0x3,s1x,s1x2,s1x3]
    ·linarith only[lev,Q,A,ut,uv,yn,ay,cm,F,M,K,high.eq,high.w2,lm,la,g,y,s0x2,s0x3,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,R,D,Q,A,B,uv,ue,yn,ay,cm,F,M,K,high.eq,high.w2,lm,la,cg,y]
theorem rP64a62p0 {P:ℤ} (hp:64≤P):Rules53 .p P ⟨70177561,69718078,-65328737,17811660,36160514,-17544390,-15938117,0,3917712,0,1000001,8102694,-15768817,0,401569,803136,1958856⟩:=by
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
  have N:=h.q.hv.2
  have Q:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,K,h.q.hi,h.b0,h.so,ur,yn,erz,kz,kwz,l,x,y]
  ·linarith only[A,B,D,K,h.q.hi,h.b0,h.so,ur,yn,erz,kz,kwz,l,x,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[B,D,F,I,J,Q,h.q.hr,h.limit,ut,av,lev,ezr,erz,az,t,y,s0x1]
   ·linarith only[A,B,D,F,I,J,h.q.hs,h.so,h.limit,ut,av,rb,lev,erz,t,y,s0x1]
   ·linarith only[B,D,F,I,J,N,Q,h.limit,ut,lev,ezr,erz,az,t,y,s0x2,s0x3]
   ·linarith only[A,B,D,F,I,J,h.q.hr,h.so,h.limit,av,rb,lev,ezr,erz,t,y,s0x3]
   ·linarith only[B,D,F,I,J,h.so,h.limit,ut,av,lev,ezr,erz,az,t,y,s0x2,s0x3]
   ·linarith only[A,D,F,I,K,N,Q,h.q.hi,un,ay,rb,lev,ez,ezr,erz,t,y,s0x3]
   ·linarith only[A,B,D,F,I,J,N,Q,h.limit,ut,rb,lev,ezr,erz,t,y,s0x3]
  ·linarith only[A,B,D,F,I,J,h.q.hr,h.q.hs,h.b0,h.so,h.limit,av,rb,lev,erz,t,y]
  ·linarith only[D,F,I,J,N,Q,h.q.hv.1,h.limit,um,ut,rb,lev,ezr,erz,az,t,y]
  ·linarith only[B,D,F,h.q.hs,h.so,h.pay.floor,ut,av,rb,lev,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[A,B,D,F,I,h.q.hs,h.so,re,rb,lev,ez,ezr,erz,kz,t,y]
  ·linarith only[B,D,F,I,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.floor,ut,av,uk,lev,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.pay.floor
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.hc
  have K:=h.b0
  have M:=h.cz
  have N:=h.q.ha
  have Q:=h.q.hL
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[B,D,F,J,K,Q,R,h.q.hv.2,ut,uv,av,uk,cm,lev,her,lf,y,s0x]
   ·linarith only[A,B,D,F,J,K,N,Q,R,h.q.hs,av,cm,lev,ef,her,lf,y,s0x]
  ·linarith only[ie,B,D,F,K,Q,R,h.q.hv.2,ut,uv,av,cm,lev,gr,her,lf,j,y]
  ·rcases hf with s0x|s0x
   ·linarith only[ie,B,F,J,K,R,h.q.hv.2,h.limit,ut,uv,av,lev,ef,her,lf,l,y,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[hg,A,B,D,F,I,J,K,N,R,av,lev,her,t,l,y,s0x,s1x]
    ·have s1x6:1≤e:=by have:=I;omega
     linarith only[hg,A,B,F,I,J,K,R,h.q.he.2,av,lev,her,t,l,y,s0x,s1x,s1x1]
  ·linarith only[ie,hw,A,D,F,I,J,K,Q,uv,av,cm,lev,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.pay.floor
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hs,re,av,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hs,re,av,rb,lev,xmu,t,l,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hs,A,B,D,J,Q,h.q.hL,h.q.hX,h.q.hs,re,ut,av,cm,rb,lev,g,t,y,s0x]
    ·linarith only[hs,B,D,J,Q,h.q.hL,re,ut,ue,cm,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·linarith only[hs,A,B,J,Q,h.q.hi,h.oddLimit,ur,ue,yn,cm,rb,lev,rv,g,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[hg,hs,A,D,F,I,J,N,Q,h.q.hH,h.q.hL,h.q.hX,h.q.hv.2,h.q.hs,um,uv,y,s0x]
   ·linarith only[hs,hL,hX,B,D,F,J,Q,re,ut,ue,rb,lev,rv,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.he.2
  have M:=h.b0
  have N:=h.pay.floor
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.q.hv.1
  have U:=h.bi
  have V:=h.mains60
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[A,K,M,N,R,ut,av,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,B,I,K,M,N,R,ut,av,lev,hg,lm,la,t,x,y,high.eq,high.w2]
   ·linarith only[A,D,K,M,N,Q,R,S,h.q.hs,ut,av,lev,hg,la,t,l,y,high.eq]
   ·linarith only[A,D,I,K,M,N,Q,R,h.q.hs,ut,av,lev,hg,lm,la,t,y,high.eq]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (24) with s1x|s1x
     ·linarith only[A,M,N,Q,R,S,h.q.hs,ut,av,lev,hg,lm,la,t,l,x,y,high.eq]
     ·rcases step53 k (37) with s2x|s2x
      ·linarith only[A,M,N,Q,R,S,h.q.hs,ut,av,hg,lm,la,t,l,x,y,s1x,high.eq]
      ·rcases splitGap53 h.q.hp (by decide) (25) with s3x|s3x
       ·linarith only[A,M,N,Q,R,S,h.q.hs,ut,av,hg,lm,la,t,l,x,y,s1x,high.eq]
       ·linarith only[A,M,N,Q,R,S,h.q.hs,ut,av,hg,lm,la,t,l,x,y,s3x,high.eq]
    ·have s0x6:1≤e:=by have:=F;omega
     linarith only[A,K,M,N,Q,R,h.so,ut,av,hg,lm,la,t,l,x,y,s0x3,high.eq]
   ·linarith only[A,F,I,K,M,Q,R,S,ut,av,lev,hg,lm,la,t,x,y,high.eq]
   ·linarith only[A,B,D,K,M,N,ut,av,cm,lev,lm,la,g,t,l,y,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[A,D,I,N,U,h.q.he.1,h.so,av,cm,lev,ie,lm,g,t,y,s0x1,high.w2,high.w5]
     ·linarith only[A,D,I,K,h.q.hv.2,ut,av,cm,lev,la,g,t,y,s0x2,s0x3,high.eq,high.w2,high.w5]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[D,I,K,N,U,h.q.hv.2,ut,uv,cm,lev,lm,g,t,y,s0x3,s1x,high.w2,high.w5]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[D,F,I,K,N,U,ut,av,cm,lev,lm,g,t,y,s0x3,s1x1,high.w2,high.w5]
     ·linarith only[A,D,I,U,h.so,ut,av,cm,lev,ie,g,t,y,s0x3,s0x4,high.eq,high.w2,high.w5]
     ·linarith only[A,D,I,U,h.so,ut,uv,av,cm,lev,lm,g,t,y,s0x3,s0x4,high.w2,high.w5]
    ·linarith only[A,B,D,I,K,M,N,ut,av,cm,lev,lm,la,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,D,I,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2,high.w5]
    ·linarith only[A,D,M,N,h.so,ut,av,lm,la,g,cg,y,s0x,s0x1,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,D,I,M,N,h.so,ut,av,lev,lm,la,cg,y,s0x,s0x1,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,B,D,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
    ·linarith only[A,B,D,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
    ·linarith only[A,B,D,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
    ·linarith only[A,B,D,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,h.so,ut,av,lm,la,g,cg,y,s0x1,s1x,high.eq,high.w2]
    ·linarith only[A,M,N,h.so,ut,av,lev,lm,la,cg,y,s0x,s0x1,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,D,I,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,F,M,Q,S,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,s1x3,high.eq]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.eq,high.w2]
    ·linarith only[A,F,K,M,Q,S,ut,av,lev,lm,la,g,cg,y,s1x,s1x2,s1x3,high.eq]
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2]
    ·linarith only[A,F,M,h.so,ut,av,lev,lm,la,cg,y,s0x1,s0x4,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2]
    ·linarith only[A,M,Q,h.so,ut,av,lev,lm,la,cg,y,s0x1,s0x4,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,D,I,K,M,N,h.q.hs,ut,av,cm,lev,lm,la,lb,cg,y,high.w2,high.w5]
theorem rP64a62p1 {P:ℤ} (hp:64≤P):Rules53 .p P ⟨67068843,67068843,-62483874,16853898,34749399,-23687389,-15114516,0,3743740,6973047,1000001,7837725,-15230784,0,399957,799913,1871870⟩:=by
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
  have N:=h.q.hv.2
  have Q:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,K,h.q.hi,h.b0,h.so,ur,yn,erz,kz,kwz,l,x,y]
  ·linarith only[A,B,D,K,h.q.hi,h.b0,h.so,ur,yn,erz,kz,kwz,l,x,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[B,D,F,I,J,h.q.hr,h.limit,ut,av,lev,ezr,erz,az,t,y,s0x1]
   ·linarith only[A,B,D,F,I,J,h.q.hs,h.limit,ut,av,rb,lev,erz,t,y,s0x1]
   ·linarith only[B,D,F,I,J,N,h.limit,ut,lev,ezr,erz,az,t,y,s0x,s0x3]
   ·linarith only[A,B,D,F,I,J,h.q.hr,h.limit,av,rb,lev,ezr,erz,t,y,s0x3]
   ·linarith only[B,D,F,I,J,h.q.hs,h.limit,ut,av,lev,erz,az,t,y,s0x2,s0x3]
   ·linarith only[A,D,F,I,h.q.hi,h.limit,un,uv,rb,lev,ez,ezr,erz,t,y,s0x3]
   ·linarith only[A,B,D,F,I,J,N,h.limit,ut,rb,lev,ezr,erz,t,y,s0x3]
  ·linarith only[A,B,D,F,I,h.q.hs,h.limit,ut,av,rb,lev,ezr,erz,kz,t,y]
  ·linarith only[D,F,I,J,N,h.q.hv.1,h.limit,h.pay.floor,um,ut,rb,lev,erz,az,t,y]
  ·linarith only[B,D,F,h.q.hs,h.pay.floor,ut,av,rb,lev,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[A,B,D,F,I,h.q.hs,ut,rb,lev,ez,ezr,kz,kwz,t,y]
  ·linarith only[B,D,F,I,h.q.he.2,h.q.hi,ut,uv,uk,lev,ez,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.pay.floor
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.hc
  have K:=h.b0
  have M:=h.cz
  have N:=h.q.ha
  have Q:=h.q.hL
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[B,D,F,J,K,Q,R,h.q.hv.2,ut,uv,av,uk,cm,lev,her,lf,y,s0x]
   ·linarith only[A,B,D,F,J,K,N,Q,R,h.q.hs,av,lev,ef,gr,her,lf,y,s0x]
  ·linarith only[ie,B,D,F,K,Q,R,h.q.hv.2,ut,uv,av,cm,lev,gr,her,lf,j,y]
  ·rcases hf with s0x|s0x
   ·linarith only[ie,B,F,J,K,R,h.q.hv.2,h.limit,ut,uv,av,lev,ef,her,lf,l,y,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[hg,A,B,D,F,I,J,K,N,R,av,lev,her,t,l,y,s0x,s1x]
    ·have s1x6:1≤e:=by have:=I;omega
     linarith only[hg,A,B,F,I,J,K,R,h.q.he.2,av,lev,her,t,l,y,s0x,s1x,s1x1]
  ·linarith only[ie,hw,A,D,F,I,J,K,Q,ut,uv,av,lev,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.pay.floor
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hs,re,av,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hs,re,av,rb,lev,xmu,t,l,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hs,A,B,D,J,Q,h.q.hL,h.q.hX,h.q.hs,re,ut,av,cm,rb,lev,g,t,y,s0x]
    ·linarith only[hs,B,D,J,Q,h.q.hX,re,ut,ue,cm,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·linarith only[hs,A,B,J,Q,h.q.hi,h.oddLimit,ur,ue,yn,cm,rb,lev,rv,g,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[hg,hs,A,D,F,I,J,N,Q,h.q.hH,h.q.hL,h.q.hX,h.q.hv.2,h.q.hs,um,av,y,s0x]
   ·linarith only[hs,hL,hX,B,D,F,J,Q,re,ut,ue,rb,lev,rv,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.he.2
  have M:=h.b0
  have N:=h.pay.floor
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.q.hv.1
  have U:=h.bi
  have V:=h.mains60
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[A,K,M,N,R,ut,av,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,B,I,K,M,N,R,ut,av,lev,hg,lm,la,t,x,y,high.eq,high.w2]
   ·linarith only[A,D,F,M,N,Q,R,S,h.q.he.1,ut,av,lev,hg,la,t,l,y,high.eq]
   ·linarith only[A,D,I,K,M,N,Q,R,h.q.hs,ut,av,lev,hg,lm,la,t,y,high.eq]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (24) with s1x|s1x
     ·linarith only[A,F,M,N,Q,R,S,h.so,ut,av,lev,hg,la,t,l,x,y,high.eq]
     ·rcases step53 k (37) with s2x|s2x
      ·linarith only[A,F,M,N,Q,R,S,h.q.he.1,ut,av,hg,la,t,l,x,y,s1x,high.eq]
      ·rcases splitGap53 h.q.hp (by decide) (25) with s3x|s3x
       ·linarith only[A,F,M,N,Q,R,S,h.so,ut,av,hg,la,t,l,x,y,s2x,high.eq]
       ·linarith only[A,F,M,N,Q,R,S,h.q.he.1,ut,av,hg,la,t,l,x,y,s3x,high.eq]
    ·have s0x6:1≤e:=by have:=F;omega
     linarith only[A,K,M,N,Q,R,h.so,ut,av,hg,lm,la,t,l,x,y,s0x3,high.eq]
   ·linarith only[A,F,I,K,M,Q,R,S,ut,av,lev,hg,lm,la,t,x,y,high.eq]
   ·linarith only[A,B,D,K,M,N,ut,av,cm,lev,lm,la,g,t,l,y,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[A,D,I,N,h.q.he.1,ut,av,cm,lev,ie,lm,g,t,y,s0x1,high.w2,high.w5]
     ·linarith only[A,B,D,I,K,ut,av,cm,lev,g,t,y,s0x2,s0x3,high.eq,high.w2,high.w5]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[D,I,K,N,h.q.hv.2,ut,uv,cm,lev,lm,g,t,y,s0x3,s1x,high.w2,high.w5]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[D,F,I,K,N,ut,av,cm,lev,lm,g,t,y,s0x3,s1x1,high.w2,high.w5]
     ·linarith only[A,D,I,N,ut,uv,av,cm,lev,g,t,y,s0x3,s0x4,high.eq,high.w2,high.w5]
     ·linarith only[A,D,I,N,ut,uv,av,cm,lev,lm,g,t,y,s0x3,s0x4,high.w2,high.w5]
    ·linarith only[A,B,D,I,K,M,N,ut,av,cm,lev,lm,la,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,D,I,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2,high.w5]
    ·linarith only[A,D,M,N,h.so,ut,av,lm,la,g,cg,y,s0x,s0x1,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,D,I,M,N,h.so,ut,av,lm,la,g,cg,y,s0x,s0x1,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,B,D,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
    ·linarith only[A,B,D,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
    ·linarith only[A,B,D,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
    ·linarith only[A,B,D,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,h.so,ut,av,lm,la,g,cg,y,s0x1,s1x,high.eq,high.w2]
    ·linarith only[A,M,N,h.so,ut,av,lev,lm,la,cg,y,s0x,s0x1,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x,s0x1,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,F,M,Q,S,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,s1x3,high.eq]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.eq,high.w2]
    ·linarith only[A,F,K,M,Q,S,ut,av,lev,lm,la,g,cg,y,s1x,s1x2,s1x3,high.eq]
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2]
    ·linarith only[A,F,M,h.so,ut,av,lev,lm,la,cg,y,s0x1,s0x4,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2]
    ·linarith only[A,M,Q,h.so,ut,av,lev,lm,la,cg,y,s0x1,s0x4,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,D,I,K,M,N,h.q.hs,ut,av,cm,lev,lm,la,lb,cg,y,high.w2,high.w5]
theorem rP64a62p2 {P:ℤ} (hp:64≤P):Rules53 .p P ⟨53356821,53356821,-47759234,11789958,27552381,-39342337,-11103921,0,2537098,0,1000000,6421537,-11769639,0,325166,809914,1402059⟩:=by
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
  have N:=h.q.hv.2
  have Q:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,h.q.hi,un,ue,ezr,erz,kwz,t,l,x,y]
  ·linarith only[A,B,D,h.q.hi,un,ue,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[B,D,F,I,h.limit,re,ut,ue,lev,ez,ezr,erz,az,t,y,s0x1]
   ·linarith only[B,D,F,I,h.q.he.2,h.limit,h.pay.floor,re,ut,ue,lev,ezr,erz,t,y,s0x1]
   ·linarith only[B,D,F,I,h.q.hv.1,h.limit,ut,lev,ez,ezr,erz,az,t,y,s0x,s0x3]
   ·linarith only[B,D,F,I,h.q.he.2,h.limit,re,ut,rb,lev,ez,ezr,erz,t,y,s0x3]
   ·linarith only[B,D,F,I,h.limit,re,ut,lev,ez,ezr,erz,az,t,y,s0x2,s0x3]
   ·linarith only[A,D,F,I,h.q.hi,h.limit,ut,uv,rb,lev,ez,ezr,erz,t,y,s0x3]
   ·linarith only[D,F,I,h.q.he.2,h.limit,h.pay.floor,re,ut,rb,lev,ez,ezr,erz,t,y,s0x3]
  ·linarith only[B,D,F,I,h.q.he.2,h.q.hs,ut,ue,rb,lev,ez,ezr,erz,t,y]
  ·linarith only[D,F,I,J,N,h.q.hv.1,h.limit,h.pay.floor,um,rb,lev,ezr,erz,az,t,y]
  ·linarith only[D,F,h.q.he.2,h.q.hs,h.pay.floor,ut,av,rb,lev,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[D,F,I,h.q.he.2,h.q.hs,h.pay.floor,ut,av,rb,lev,ez,ezr,kz,kwz,t,y]
  ·linarith only[B,D,F,I,h.q.he.2,h.q.hi,ut,uv,uk,lev,ez,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.pay.floor
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.hc
  have K:=h.b0
  have M:=h.cz
  have N:=h.q.ha
  have Q:=h.q.hL
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[B,D,F,K,Q,R,h.q.he.2,h.q.hv.2,ut,uv,av,uk,cm,lev,her,lf,y,s0x]
   ·linarith only[A,B,D,F,K,Q,R,h.q.he.2,h.q.hs,ut,av,cm,lev,ef,her,lf,y,s0x]
  ·linarith only[B,D,F,K,Q,R,h.q.he.2,h.q.hv.2,ut,uv,av,cm,lev,ef,gr,her,j,y]
  ·rcases hf with s0x|s0x
   ·linarith only[B,D,F,K,h.q.he.2,h.q.hv.2,ut,uv,av,cm,lev,ef,her,lf,t,l,y,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[A,B,D,F,I,K,h.q.he.2,ut,av,cm,lev,ef,her,t,l,y,s0x,s1x]
    ·have s1x6:1≤e:=by have:=I;omega
     linarith only[A,B,D,F,I,J,K,R,h.q.he.2,av,lev,ef,her,t,l,y,s0x,s1x1]
  ·linarith only[hw,A,D,F,K,Q,h.q.he.2,h.q.hv.2,ut,uv,av,cm,lev,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.pay.floor
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hs,re,av,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hs,re,av,rb,lev,xmu,t,l,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hs,A,B,D,J,Q,h.q.hL,h.q.hX,h.q.hs,re,ut,av,cm,rb,lev,xmu,t,y,s0x]
    ·linarith only[hs,B,D,F,J,Q,re,ut,ue,cm,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·linarith only[hs,A,B,D,I,J,Q,h.q.hi,ut,av,ue,cm,lev,rv,g,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[hg,hs,A,B,D,F,I,N,h.q.hH,h.q.hL,h.q.hX,h.q.hv.2,h.q.hs,ut,av,rb,y,s0x]
   ·linarith only[hs,hL,hX,B,D,F,J,Q,re,ut,ue,rb,lev,rv,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.he.2
  have M:=h.b0
  have N:=h.pay.floor
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.q.hv.1
  have U:=h.bi
  have V:=h.mains60
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[A,K,M,N,R,ut,av,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,B,I,K,M,N,R,ut,av,lev,hg,lm,la,t,x,y,high.eq,high.w2]
   ·linarith only[A,D,K,M,N,Q,R,S,h.q.hs,ut,av,lev,hg,la,t,l,y,high.eq]
   ·linarith only[A,D,I,K,M,N,Q,R,h.q.hs,ut,av,lev,hg,lm,la,t,y,high.eq]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (24) with s1x|s1x
     ·linarith only[A,F,K,M,Q,R,S,ut,av,lev,hg,la,t,l,x,y,s1x,high.eq]
     ·rcases step53 k (37) with s2x|s2x
      ·linarith only[A,F,K,M,N,R,S,ut,av,hg,la,t,l,x,y,s1x,s2x,high.eq]
      ·rcases splitGap53 h.q.hp (by decide) (25) with s3x|s3x
       ·linarith only[A,F,K,M,Q,R,S,ut,av,lev,hg,la,t,l,x,y,s3x,high.eq]
       ·linarith only[A,F,K,M,N,Q,R,S,ut,av,hg,la,t,l,x,y,s3x,high.eq]
    ·have s0x6:1≤e:=by have:=F;omega
     linarith only[A,K,M,N,R,ut,av,lev,hg,la,t,l,x,y,s0x,s0x1,s0x3,high.eq]
   ·linarith only[A,F,I,K,M,Q,R,S,ut,av,lev,hg,lm,la,t,x,y,high.eq]
   ·linarith only[A,D,K,N,Q,ut,av,cm,lev,lm,g,t,l,y,high.eq,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[A,D,I,K,M,N,Q,av,cm,lev,lm,la,g,t,y,s0x1,high.w2,high.w5]
     ·linarith only[A,B,D,I,K,ut,av,cm,lev,g,t,y,s0x2,s0x3,high.eq,high.w2,high.w5]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[D,I,K,N,h.q.hv.2,ut,uv,cm,lev,lm,g,t,y,s0x3,s1x,high.w2,high.w5]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[A,D,I,K,N,ut,av,cm,lev,lm,g,t,y,s0x3,s1x1,high.w2,high.w5]
     ·linarith only[A,D,I,K,Q,h.q.hv.2,ut,av,cm,lev,lm,g,t,y,s0x3,high.w2,high.w5]
     ·linarith only[A,D,I,K,Q,h.q.hv.2,ut,av,cm,lev,lm,g,t,y,s0x3,high.w2,high.w5]
    ·linarith only[A,D,I,K,N,Q,h.q.hv.2,ut,av,cm,lev,lm,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,D,I,K,M,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2,high.w5]
    ·linarith only[A,D,K,M,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,s1x2,high.w2,high.w5]
    ·linarith only[A,D,I,K,M,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,av,lev,lm,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,B,D,K,M,N,Q,av,lev,la,g,cg,y,s0x2,s1x,s1x2,high.eq,high.w2]
    ·linarith only[A,B,D,I,K,M,N,Q,av,lev,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.eq,high.w2]
    ·linarith only[A,B,D,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,s1x2,high.eq,high.w2]
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,K,M,Q,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2]
    ·linarith only[A,B,D,K,M,h.q.hv.2,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.w2]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,K,M,Q,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2]
    ·linarith only[A,D,K,M,Q,h.q.hv.2,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.w2]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,D,I,K,M,h.so,ut,av,lev,lm,la,g,cg,y,s0x,s0x1,s1x,high.eq]
    ·linarith only[A,K,M,h.q.hs,h.so,ut,av,lev,lm,la,cg,y,s0x1,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,D,I,K,M,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,Q,av,lev,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,B,F,K,M,Q,av,lev,la,cg,y,s0x2,s0x3,s1x,s1x2,s1x3,high.eq,high.w2]
    ·linarith only[A,B,D,I,K,M,N,Q,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.eq,high.w2]
    ·linarith only[A,F,K,M,Q,S,ut,av,lev,lm,la,g,cg,y,s1x,s1x2,s1x3,high.eq]
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,h.q.hv.2,h.so,av,lev,lm,la,g,cg,y,s0x1,s0x2,s1x]
    ·linarith only[A,K,M,Q,h.q.hs,ut,av,lev,lm,la,cg,y,s0x2,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,h.q.hs,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,h.q.hv.2,ut,av,lev,lm,la,g,cg,y,s0x1,s0x2,s1x]
    ·linarith only[A,K,M,Q,h.q.hs,ut,av,lev,lm,la,cg,y,s0x2,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,h.q.hs,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,D,I,K,M,N,h.q.hs,ut,av,cm,lev,lm,la,lb,cg,y,high.w2,high.w5]
theorem rP64a62p3 {P:ℤ} (hp:128≤P):Rules53 .p P ⟨42689676,42689675,-38944443,7963314,24038965,-13805471,-7575012,0,2223200,0,1000001,6428424,-11630813,0,491526,907172,1158860⟩:=by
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
  have N:=h.q.hv.2
  have Q:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,K,h.q.hi,h.so,ur,yn,ezr,erz,kz,kwz,l,x,y]
  ·linarith only[A,B,D,K,h.q.hi,h.so,ur,yn,ezr,erz,kz,kwz,l,x,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[B,D,F,I,N,Q,h.q.hv.1,h.q.hr,h.limit,h.pay.floor,lev,ez,ezr,az,t,y,s0x1]
   ·linarith only[A,B,D,F,I,J,h.so,h.limit,ut,av,rb,lev,ezr,erz,t,y,s0x1]
   ·linarith only[D,F,I,J,N,Q,h.q.hv.1,h.limit,h.pay.floor,ut,lev,erz,az,t,y,s0x,s0x3]
   ·linarith only[A,B,D,F,I,J,N,h.q.hr,h.so,h.limit,rb,lev,ezr,erz,t,y,s0x3]
   ·linarith only[B,D,F,I,J,N,Q,h.limit,ut,lev,ezr,erz,az,t,y,s0x2,s0x3]
   ·linarith only[A,D,F,I,K,N,Q,h.limit,uv,ay,rb,lev,ez,ezr,erz,t,y,s0x3]
   ·linarith only[B,D,F,I,N,Q,h.limit,h.pay.floor,ut,rb,lev,ez,ezr,erz,t,y,s0x3]
  ·linarith only[A,B,D,F,I,J,h.q.hs,h.so,h.limit,ut,av,rb,lev,erz,az,t,y]
  ·linarith only[D,F,I,J,N,Q,h.q.hv.1,h.limit,h.pay.floor,um,ut,rb,lev,erz,az,t,y]
  ·linarith only[B,D,F,h.q.hs,h.so,h.pay.floor,ut,av,rb,lev,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[B,D,F,I,h.q.hs,h.so,h.pay.floor,ut,av,rb,lev,ez,ezr,kz,kwz,t,y]
  ·linarith only[B,D,F,I,h.q.he.2,h.q.hs,h.so,h.pay.floor,ut,av,uk,lev,ez,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.pay.floor
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.hc
  have K:=h.b0
  have M:=h.cz
  have N:=h.q.ha
  have Q:=h.q.hL
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[A,B,D,F,K,Q,R,h.q.he.2,h.q.hv.2,ut,av,uk,cm,lev,her,lf,y,s0x]
   ·linarith only[A,B,D,F,K,Q,R,h.q.he.2,h.q.hv.2,ut,av,cm,lev,ef,her,lf,y,s0x]
  ·linarith only[A,B,D,F,I,K,Q,R,h.q.he.2,h.q.hv.2,uv,av,cm,lev,gr,her,j,y]
  ·rcases hf with s0x|s0x
   ·linarith only[B,F,J,K,R,h.q.hv.2,h.limit,ut,uv,av,cm,lev,ef,her,lf,l,y,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[A,B,D,F,I,J,K,N,R,av,lev,ef,her,t,l,y,s0x,s1x]
    ·have s1x6:1≤e:=by have:=I;omega
     linarith only[hg,A,B,F,I,J,K,R,h.q.he.2,av,lev,her,t,l,y,s0x,s1x,s1x1]
  ·linarith only[ie,hw,B,D,F,K,Q,h.q.hv.2,ut,uv,av,cm,lev,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.pay.floor
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hs,re,av,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hs,re,av,rb,lev,xmu,t,l,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hs,A,B,D,J,Q,h.q.hL,h.q.hX,h.q.hs,re,ut,av,cm,rb,lev,lmu,t,y,s0x]
    ·linarith only[hg,hs,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·linarith only[hs,A,B,D,I,J,Q,h.q.hi,ut,av,ue,cm,lev,rv,g,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[hg,hs,A,B,D,F,J,N,Q,h.q.hH,h.q.hL,h.q.hX,h.q.hv.2,h.q.hs,av,rb,rv,y,s0x]
   ·linarith only[hs,hL,B,D,F,I,J,Q,ut,av,ue,rb,lev,rv,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.he.2
  have M:=h.b0
  have N:=h.pay.floor
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.q.hv.1
  have U:=h.bi
  have V:=h.mains60
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[A,B,K,M,R,ut,av,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,B,I,K,M,N,R,ut,av,lev,hg,lm,la,t,x,y,high.eq,high.w2]
   ·linarith only[A,D,F,K,M,N,Q,R,S,ut,av,lev,hg,la,t,l,y,high.eq]
   ·linarith only[A,D,I,K,M,N,Q,R,S,h.q.hs,ut,av,lev,hg,la,t,y,high.eq]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (24) with s1x|s1x
     ·linarith only[A,K,M,N,Q,R,ut,av,lev,hg,lm,la,t,l,x,y,s1x,high.eq]
     ·rcases step53 k (37) with s2x|s2x
      ·linarith only[A,K,M,Q,R,h.q.hv.2,h.so,ut,av,lev,hg,lm,la,l,x,y,s2x,high.eq]
      ·rcases splitGap53 h.q.hp (by decide) (25) with s3x|s3x
       ·linarith only[A,K,M,N,Q,R,ut,av,lev,hg,lm,la,t,l,x,y,s3x,high.eq]
       ·linarith only[A,K,M,N,Q,R,S,ut,av,lev,hg,lm,la,t,l,x,y,high.eq]
    ·have s0x6:1≤e:=by have:=F;omega
     linarith only[A,K,M,N,R,ut,av,lev,hg,lm,la,t,l,x,y,s0x1,s0x3,high.eq]
   ·linarith only[A,F,I,K,M,N,Q,R,S,ut,av,lev,hg,la,t,x,y,high.eq]
   ·linarith only[D,K,N,Q,U,h.q.hv.2,ut,av,cm,lev,lm,g,t,l,y,high.eq,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[A,D,I,N,Q,U,h.q.hv.2,av,cm,lev,ie,lm,g,t,y,s0x1,high.w2,high.w5]
     ·linarith only[A,B,D,I,K,h.q.hv.2,ut,av,cm,lev,la,g,t,y,s0x3,high.eq,high.w2,high.w5]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[A,D,I,K,N,U,h.q.hv.2,ut,uv,cm,lev,lm,g,t,y,s0x3,high.w2,high.w5]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[A,D,I,K,N,U,ut,av,cm,lev,lm,g,t,y,s0x3,s1x1,high.w2,high.w5]
     ·linarith only[A,B,D,I,U,h.q.hv.2,ut,av,cm,lev,g,t,y,s0x3,s0x4,high.eq,high.w2,high.w5]
     ·linarith only[A,D,I,Q,U,h.q.hv.2,ut,av,cm,lev,lm,g,t,y,s0x3,s0x4,high.w2,high.w5]
    ·linarith only[A,D,I,K,N,Q,U,h.q.hv.2,ut,av,cm,lev,lm,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,D,I,K,M,ut,av,lev,lm,la,g,cg,y,s0x,s0x1,s1x,high.eq,high.w2]
    ·linarith only[A,B,D,K,M,ut,av,lm,la,g,cg,y,s0x,s0x1,s1x,s1x2,high.eq,high.w2]
    ·linarith only[A,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x,s0x1,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,av,lev,lm,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,B,D,K,M,N,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,high.eq,high.w2]
    ·linarith only[A,B,D,I,N,Q,av,lev,lm,la,g,cg,y,s0x2,s0x3,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.eq,high.w2]
    ·linarith only[A,B,D,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,s1x2,high.eq,high.w2]
    ·linarith only[A,B,D,I,K,N,ut,av,lev,lm,la,g,cg,y,s0x3,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x1,s0x2,s1x,high.w2]
    ·linarith only[A,B,D,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,s1x2,high.w2]
    ·linarith only[A,B,D,I,N,ut,av,lev,lm,la,g,cg,y,s0x2,s0x3,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2⟩|s1x
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x1,s0x2,s1x,high.w2]
    ·linarith only[A,B,D,M,N,h.so,ut,av,lev,lm,la,g,cg,y,s0x1,s1x,s1x2,high.w2]
    ·linarith only[A,B,D,I,N,ut,av,lev,lm,la,g,cg,y,s0x2,s0x3,s1x,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases V high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,ut,av,lm,la,g,cg,y,s0x,s0x1,s1x,high.eq,high.w2]
    ·linarith only[A,K,M,h.q.hs,ut,av,lev,lm,la,cg,y,s0x,s0x1,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,D,I,K,M,ut,av,lev,lm,la,g,cg,y,s0x,s0x1,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,av,lev,lm,la,g,cg,y,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,B,F,M,Q,av,lev,lm,la,g,cg,y,s0x2,s1x,s1x2,s1x3,high.eq,high.w2]
    ·linarith only[A,B,D,I,M,N,Q,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.eq,high.w2]
    ·linarith only[A,F,K,M,Q,S,ut,av,lev,lm,la,g,cg,y,s1x,s1x2,s1x3,high.eq]
    ·linarith only[A,B,D,I,K,M,N,ut,av,lev,lm,la,g,cg,y,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,N,h.so,av,lm,la,g,cg,y,s0x1,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,B,M,N,ut,av,lev,lm,la,cg,y,s0x1,s0x2,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
   ·rcases top with s1x|⟨s1x,s1x2,s1x3⟩|s1x
    ·linarith only[A,B,D,I,M,N,h.so,av,lm,la,g,cg,y,s0x1,s0x2,s1x,high.eq,high.w2]
    ·linarith only[A,B,M,N,ut,av,lev,lm,la,cg,y,s0x1,s0x2,s1x,s1x2,s1x3,high.w2,high.w5]
    ·linarith only[A,B,D,I,M,N,ut,av,lev,lm,la,g,cg,y,s0x2,s1x,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,B,D,I,K,M,N,ut,av,cm,lev,lm,la,lb,cg,y,high.eq,high.w2]
