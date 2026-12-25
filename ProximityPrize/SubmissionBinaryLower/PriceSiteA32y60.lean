import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rA32y60p2:Rules53 .a 32 ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.oddLimit
  have M:=h.q.he.1
  have N:=h.q.hv.2
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,D,I,M,A,un,yn,B,J,ezr,erz,kz,l,y,K]
  ·linarith only[lev,D,I,N,M,A,un,yn,B,ezr,kz,t,l,qz,y,K]
  ·linarith only[lev,D,I,M,A,un,yn,B,J,F,ezr,erz,kz,t,y,K]
  ·linarith only[lev,D,I,M,A,un,yn,B,F,ezr,erz,kz,t,qz,y,K]
  ·linarith only[lev,I,N,M,A,un,uv,yn,B,J,F,erz,kz,t,y,K]
  ·rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[lev,D,I,ut,uv,av,uk,ay,B,J,F,ez,kz,kwz,t,y,s0x]
   ·rcases h.neg hz with s1x|⟨s1x,s1x1⟩
    ·rcases h.zeros60 with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[lev,D,I,Q,uv,av,yn,ay,B,J,F,ez,t,y,s0x,s1x,s2x]
     ·linarith only[lev,D,Q,ut,uv,av,ay,B,J,F,ez,kz,t,y,s0x,s1x,s2x]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
    ·rcases h.zeros60 with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[lev,D,I,uv,av,ay,B,J,F,ez,kz,t,y,s0x,s1x,s1x1,s2x]
     ·rcases splitGap53 h.q.hp (by decide) (4) with s3x|s3x
      ·linarith only[lev,D,I,ut,av,ay,B,J,F,ez,kz,t,y,s1x,s1x1,s2x,s3x]
      ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,erz,kz,t,y,s1x1,s3x]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
  ·linarith only[lev,D,I,A,un,uv,yn,B,F,ezr,kz,kwz,t,qz,y,K]
  ·linarith only[lev,D,I,N,A,uv,yn,B,J,F,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.q.hi
  have J:=h.q.hc
  have K:=h.bi
  have M:=h.so
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,K,D,h.q.hK,h.q.he.2,M,A,un,uv,yn,J,cm,N,F,her,y,s0x]
   ·linarith only[lev,I,K,h.q.ha,M,A,un,uv,yn,J,cm,N,F,her,t,y,B,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,I,K,D,M,A,uv,yn,J,cm,N,F,her,t,y,B,s0x]
   ·linarith only[lev,I,K,D,h.q.ha,M,A,uv,yn,J,cm,N,F,her,j,y,B,s0x]
  ·linarith only[lev,I,K,M,A,un,uv,yn,cm,N,ie,gr,her,t,l,y,B]
  ·linarith only[lev,I,K,D,M,A,uv,yn,cm,N,F,ie,gr,her,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,F,Q,B,J,A,un,uv,yn,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,F,Q,B,J,A,un,uv,yn,N,K,hg,hs,rv,t,l,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,I,Q,B,J,A,uv,ue,yn,N,cm,K,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,I,re,J,ut,av,ue,yn,ay,cm,K,ie,hk,rv,l,y,g,s0x]
    ·have s0x6:1≤e:=by have:=D;omega
     have s0x7:=hv s0x
     rcases splitGap53 h.q.hp (by decide) (0) with s1x|s1x
     ·linarith only[lev,D,I,B,J,ut,uv,yn,cm,K,hk,rv,l,y,g,s0x7,s1x]
     ·linarith only[lev,D,I,F,B,J,A,uv,yn,cm,K,hk,rv,l,y,g,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,D,I,Q,B,J,A,uv,yn,N,cm,K,hs,rv,hL,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,D,I,F,B,J,A,uv,yn,cm,K,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,D,I,B,J,A,uv,ue,yn,cm,K,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,yn,K,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,I,F,re,J,ut,ue,yn,K,ie,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=D;omega
       have s3x7:=hv s3x
       rcases splitGap53 h.q.hp (by decide) (0) with s4x|s4x
       ·linarith only[lev,D,I,B,J,ut,uv,yn,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x7,s4x]
       ·linarith only[lev,D,I,F,B,J,A,uv,yn,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,yn,cm,K,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.q.hc
  have K:=h.q.hi
  have M:=h.b0
  have N:=h.so
  have Q:=h.bi
  have R:=h.q.ha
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
   ·linarith only[lev,M,D,R,B,re,A,uv,yn,J,F,hg,high.eq,high.w2,la,y,t,l]
   ·linarith only[lev,M,D,R,B,A,uv,av,yn,J,F,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,M,D,R,B,A,uv,av,yn,J,F,hg,high.eq,high.w2,la,y,t,l]
   ·linarith only[lev,M,D,R,B,A,uv,av,yn,J,F,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,B,re,N,A,uv,ue,ay,J,cm,F,high.eq,hw,high.w2,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,M,D,R,B,N,ut,av,yn,J,F,I,hg,high.eq,la,y,t,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·linarith only[lev,K,M,N,A,uv,av,yn,J,F,I,hg,ie,high.eq,la,y,t,s0x,s1x]
     ·rcases S with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,K,Q,B,N,uv,av,ay,J,F,I,high.eq,la,y,t,s0x,s2x,s3x]
       ·linarith only[lev,M,N,ut,av,yn,J,cm,F,I,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith only[lev,K,M,N,ut,av,yn,J,F,I,high.eq,la,y,t,s0x,s2x,s3x,s3x2]
       ·linarith only[lev,K,N,ut,av,yn,J,F,I,high.eq,high.w2,la,y,t,s0x,s2x,s3x1,s3x2]
       ·linarith only[lev,K,N,ut,av,yn,J,F,I,high.eq,high.w2,la,y,t,s0x,s2x,s3x1,s3x2]
      ·have s2x6:1≤e:=by have:=K;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[lev,M,D,B,A,uv,yn,J,F,I,hg,high.eq,la,y,t,s2x1,s2x3,s3x]
       ·linarith only[lev,K,Q,N,A,un,uv,ay,cm,F,I,ie,high.eq,la,g,y,t,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith only[lev,K,Q,B,uv,av,ay,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·linarith only[lev,Q,D,B,uv,av,ay,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,Q,D,A,ut,av,yn,cm,F,high.eq,high.w2,la,g,y,t,l,s0x2,s1x]
     ·have s1x6:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,ut,ay,cm,F,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,Q,B,ut,av,yn,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·have s1x6:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,ut,ay,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5]
    ·linarith only[lev,Q,D,ut,yn,ay,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
    ·linarith only[lev,Q,D,ut,yn,ay,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,Q,B,A,ut,uv,av,yn,cm,F,I,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,Q,R,B,A,uv,yn,J,cm,F,I,high.eq,high.w2,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,M,D,B,N,A,uv,ue,ay,F,I,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,M,D,B,N,A,uv,ue,ay,F,I,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,M,D,B,re,N,A,uv,ay,J,F,I,high.eq,hw,high.w2,la,cg,y]
