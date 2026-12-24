import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rF32y60p0:Rules53 .f 32 ⟨1973685818,1949469895,-1830647198,477497844,1034686561,-989114738,-191515386,0,273669976,1803859656,27494258,280160328,-719638152,81075117,65880912,0,15203888⟩:=by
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
  ·linarith only[lev,N,h.so,B,A,ue,yn,D,J,ezr,erz,kz,kwz,l,y,I]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,K,M,B,ur,ue,yn,D,J,F,erz,az,ar,t,y,I,s0x,s0x1]
   ·linarith only[lev,K,B,A,ur,ue,yn,D,rb,J,F,ezr,erz,ar,t,y,I,s0x1]
   ·linarith only[lev,K,M,h.q.he.1,B,A,ut,ur,D,J,F,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,K,B,A,ur,ue,yn,D,rb,J,F,ezr,erz,ar,t,y,I,s0x3]
   ·linarith only[lev,K,M,B,A,ut,ur,ue,D,J,F,ezr,erz,az,t,y,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,K,h.q.hv.2,B,A,un,D,J,F,ez,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,K,M,B,ur,ue,yn,D,J,F,erz,az,ar,t,y,I,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·rcases step53 w (-1) with s4x|s4x
       ·linarith only[lev,K,M,A,ur,ue,yn,D,J,F,ezr,erz,t,y,I,s0x3,s1x,s4x]
       ·linarith only[lev,N,K,A,ut,D,J,F,ezr,ar,t,y,s0x3,s1x,s2x,s3x,s4x]
      ·linarith only[lev,K,re,A,ut,ue,D,J,F,ezr,erz,ar,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[lev,K,B,ut,ur,ue,D,J,F,erz,az,t,y,s0x3,s1x,s2x7,s2x8]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,K,h.q.hv.2,A,un,D,rb,J,F,ez,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,K,M,B,ur,ue,yn,D,J,F,erz,az,ar,t,y,I,s1x,s1x1]
    ·linarith only[lev,K,re,A,un,yn,ay,D,J,F,ezr,erz,ar,t,y,I,s0x3,s1x]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[lev,N,h.q.he.2,h.so,B,ut,uk,D,J,F,ez,kz,kwz,low,y,s0x]
   ·linarith only[lev,N,K,h.q.he.2,B,ut,uv,uk,D,J,F,ez,kz,kwz,y,s0x]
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
   ·linarith only[lev,I,h.b0,h.q.ha,D,h.so,B,A,uv,uk,F,h.cz,J,hg,her,lf,y,x]
   ·linarith only[lev,h.b0,D,h.so,B,A,uv,uk,F,h.cz,J,ie,gr,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,I,h.b0,h.q.ha,D,h.so,B,A,uv,F,h.pay.floor,h.cz,J,hg,gr,lf,t,y]
   ·linarith only[lev,I,h.b0,D,h.so,B,A,uv,uk,F,h.cz,hg,gr,lf,a1,l,y]
   ·linarith only[lev,I,h.b0,h.q.ha,D,B,A,uv,F,h.pay.floor,h.cz,J,hg,ef,gr,lf,a1,y]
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
    ·linarith only[lev,K,N,Q,D,I,B,A,uv,uk,F,rb,J,hg,hs,lmu,t,y,s0x]
    ·linarith only[lev,N,D,I,B,A,uv,uk,F,rb,J,hg,ie,hs,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,N,Q,D,I,B,A,uv,uk,F,rb,J,hg,ie,hs,t,l,y,s0x]
    ·linarith only[lev,N,D,I,B,A,uv,uk,F,rb,J,hg,ie,hs,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,N,Q,D,I,B,A,uv,uk,F,rb,J,hg,ie,hs,lmu,t,y,s0x]
    ·linarith only[lev,K,N,D,I,B,A,uv,F,rb,J,hg,ie,hk,lmu,t,y,s0x]
   ·linarith only[lev,K,D,I,B,A,uv,uk,ur,cm,J,ie,hs,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,N,Q,D,I,B,A,uv,uk,F,rb,J,ie,hs,hL,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,N,D,I,B,A,uv,uk,cm,rb,J,ie,hs,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,I,B,A,uv,uk,ur,cm,rb,J,ie,hs,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,I,B,A,uv,uk,ur,rb,J,ie,hs,rv,hL,lmu,g,y,s0x,s2x1]
     ·linarith only[lev,K,D,I,B,A,uv,uk,ur,J,ie,hs,rv,y,s0x,s1x,s2x,s2x1]
     ·linarith only[lev,I,B,A,uv,uk,ur,F,cm,rb,J,ie,hs,rv,lmu,y,s0x,s2x1]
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
   ·linarith only[lev,N,M,B,Q,A,F,av,uk,K,J,hg,high.eq,lm,lb,y,t,l]
   ·linarith only[lev,N,M,B,Q,A,F,av,K,J,I,hg,high.eq,lm,la,lb,y,t]
   ·linarith only[lev,D,N,B,Q,A,F,av,K,J,hg,high.eq,high.w2,lm,la,lb,y,l]
   ·linarith only[lev,D,N,h.q.hv.1,M,B,h.q.hs,A,ut,av,K,J,I,hg,high.eq,la,y,t]
   ·linarith only[lev,D,N,B,Q,A,F,av,K,J,hg,high.eq,high.w2,lm,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,N,M,B,Q,A,ut,av,K,J,I,hg,high.eq,lm,la,y,t,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[lev,N,h.q.hv.1,M,Q,A,ut,av,K,J,I,hg,ie,high.eq,y,t,s1x,s2x]
      ·linarith only[lev,D,N,B,Q,A,F,ut,av,cm,J,I,ie,high.eq,g,y,t,s2x]
     ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,D,N,Q,A,av,K,J,I,high.eq,high.w2,lm,la,y,t,s0x,s1x,s3x]
       ·linarith only[lev,D,N,A,ut,av,K,cm,J,I,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith only[lev,D,N,Q,A,ut,av,K,J,I,high.eq,la,y,t,s0x,s1x,s2x,s3x2]
       ·linarith only[lev,D,N,Q,A,ut,av,K,J,I,high.eq,high.w2,la,y,t,s0x,s1x,s3x1]
       ·linarith only[lev,D,N,Q,A,ut,av,K,J,I,high.eq,high.w2,la,y,t,s0x,s1x,s3x1]
      ·have s2x6:1≤e:=by have:=D;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[lev,D,N,Q,A,ut,av,K,J,I,hg,high.eq,y,t,s1x,s2x1,s2x3,s3x]
       ·linarith only[lev,D,N,Q,A,ut,uv,av,K,cm,J,I,high.eq,high.w2,y,s1x,s2x1,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,D,h.bi,M,B,A,av,cm,J,high.w2,high.w5,lm,g,y,t,l,s0x,s0x1]
    ·linarith only[lev,D,h.bi,M,B,ut,av,cm,J,high.eq,high.w2,high.w5,g,y,t,l,s0x1,s0x3]
    ·linarith only[lev,D,h.bi,B,ut,uv,cm,J,ie,high.w2,high.w5,lm,g,y,t,l,s0x1,s0x3]
    ·linarith only[lev,h.bi,M,B,ut,av,cm,J,ie,high.w2,high.w5,lm,g,y,t,l,s0x3,s0x4]
    ·linarith only[lev,D,h.bi,B,ut,uv,cm,J,high.w2,high.w5,lm,g,y,t,l,s0x,s0x3,s0x4]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,N,M,B,A,ut,av,cm,J,I,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,N,M,B,Q,A,ut,av,cm,J,I,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,N,M,B,Q,A,F,av,uk,J,I,high.eq,high.w2,lm,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,N,M,B,Q,A,F,av,uk,J,I,high.eq,high.w2,lm,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,M,B,Q,A,F,uv,av,uk,cm,J,I,high.w2,lm,lb,cg,y]
theorem rF32y60p1:Rules53 .f 32 ⟨2029634017,1930810592,-1812994811,486604894,1011053514,-1363647747,-176619816,0,309870406,308141973,27230149,325179979,-687156551,2120,42400405,288621,17223040⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.he.2
  have M:=h.bi
  have N:=h.q.hi
  have Q:=h.pay.floor
  have R:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,N,M,A,B,un,ue,D,J,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,M,A,ur,ue,yn,D,rb,J,F,I,erz,az,ar,t,y,R,s0x,s0x1]
   ·linarith only[lev,M,re,A,B,ue,D,Q,rb,J,F,I,ezr,erz,ar,t,y,s0x1]
   ·linarith only[lev,M,h.q.hr,A,B,ut,ur,ue,D,J,F,I,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,M,re,A,B,ue,D,Q,rb,J,F,I,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,M,re,A,B,ut,ue,D,J,F,I,ezr,erz,az,t,y,s0x2,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,M,re,A,B,ut,D,J,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,M,A,ur,ue,yn,D,rb,J,F,I,erz,az,ar,t,y,R,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·linarith only[lev,M,re,B,ue,D,J,F,I,ezr,erz,ar,t,y,s0x3,s1x,s2x,s3x]
      ·linarith only[lev,M,h.q.hv.1,re,ut,ue,D,J,F,I,ezr,erz,ar,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[lev,M,A,B,ut,ue,D,J,F,I,ezr,erz,t,y,s0x3,s1x,s2x1,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,M,re,A,B,ue,D,J,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,M,A,ur,ue,yn,D,rb,J,F,I,erz,az,ar,t,y,R,s1x,s1x1]
    ·linarith only[lev,M,re,A,B,ut,ue,D,J,F,I,ezr,erz,ar,t,y,s0x3,s1x]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[lev,N,K,h.so,A,ut,uk,D,J,F,I,ez,kz,kwz,low,y,s0x]
   ·rcases h.zeros60 with ⟨s1x,s1x1⟩|⟨s1x,s1x1⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩
    ·linarith only[lev,N,M,K,A,av,uk,D,J,F,I,ez,kz,kwz,y,s0x,s1x,s1x1]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s3x|s3x
      ·linarith only[lev,K,h.so,A,B,uv,uk,ue,D,Q,J,F,I,kz,kwz,az,y,s3x]
      ·linarith only[lev,N,M,K,A,ut,uk,D,J,F,I,ez,kz,y,s0x,s2x,s3x]
     ·linarith only[lev,N,M,A,ut,uk,D,J,F,I,ez,kz,kwz,y,s0x,s2x,s2x1]
    ·linarith only[lev,N,M,K,A,ut,uv,D,J,F,I,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,N,M,K,A,ut,uv,D,J,F,I,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,N,M,K,A,ut,uv,D,J,F,I,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,N,K,h.so,A,B,ut,uv,D,J,F,I,kz,kwz,y,s0x,s1x1,s1x3]
    ·linarith only[lev,N,K,h.so,A,B,ut,uv,D,J,F,I,kz,kwz,y,s0x,s1x1,s1x3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.pay.pos
  have J:=h.q.ha
  have K:=h.q.hL
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,M,J,D,h.so,I,A,uv,uk,ue,h.q.hc,B,N,K,F,hg,her,y,x]
   ·linarith only[lev,M,h.q.hv.2,D,h.so,I,A,uv,ue,h.q.hc,N,K,F,hg,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,h.q.hi,M,J,D,h.so,I,A,uv,cm,B,N,K,F,ef,gr,her,t,y]
   ·linarith only[lev,h.q.hi,M,J,D,A,uv,ue,cm,B,N,F,ef,gr,her,lf,a1,l,y]
   ·linarith only[lev,h.q.hi,M,J,D,A,uv,ue,cm,B,N,K,F,ef,gr,her,lf,a1,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.pay.floor
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.ha
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,J,Q,D,K,B,A,uv,av,ue,R,N,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,R,I,N,hg,hk,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,J,Q,D,K,B,A,uv,av,ue,R,N,hg,hs,xmu,t,l,y,s0x]
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,R,I,N,hg,hk,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,J,Q,D,K,B,A,uv,av,ue,R,N,hg,hs,lmu,xmu,t,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
     ·linarith only[lev,J,h.q.hv.2,D,K,B,A,ut,uv,R,N,hg,hk,lmu,xmu,t,y,s0x,s1x]
     ·linarith only[lev,F,J,h.q.hv.2,D,K,B,A,uv,cm,N,hk,lmu,l,x,y,g,s0x,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,F,J,D,re,K,B,A,ue,cm,rb,N,hk,l,x,y,g,s0x]
    ·have s0x6:1≤e:=by have:=F;omega
     have s0x7:=hv s0x
     linarith only[lev,F,J,D,K,B,ut,uv,ue,cm,N,hk,rv,l,x,y,g,s0x7]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,J,Q,D,K,B,A,uv,av,ue,R,cm,I,N,hs,hL,hX,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,cm,I,N,hk,rv,lmu,xmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,J,Q,D,K,B,A,uv,ue,cm,I,N,hk,rv,xmu,g,y,s0x,s1x,s2x]
     ·linarith only[lev,J,D,K,B,A,uv,ue,rb,N,hk,rv,hL,hX,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,F,J,D,K,B,A,un,ue,N,hk,xmu,y,s0x,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=F;omega
       have s3x7:=hv s3x
       linarith only[lev,F,J,D,K,B,ut,uv,ue,N,hk,rv,xmu,y,s1x,s1x1,s2x,s2x1,s3x7]
     ·linarith only[lev,J,D,K,B,A,uv,ue,cm,rb,N,hk,rv,hL,hX,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.pay.pole.1
  have F:=h.pay.floor
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.q.hc
  have R:=h.q.ha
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
   ·linarith only[lev,N,B,A,D,ut,uv,av,ue,Q,F,J,hg,high.eq,la,y,t,l,x]
   ·linarith only[lev,N,B,A,D,ut,uv,av,ue,Q,F,J,I,hg,high.eq,la,y,t,x]
   ·linarith only[lev,N,B,A,D,ut,uv,av,ue,Q,F,J,K,hg,high.eq,la,y,t,l]
   ·linarith only[lev,M,N,R,B,A,ut,av,Q,F,J,I,K,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,N,R,B,A,D,uv,av,Q,F,J,hg,high.eq,high.w2,lm,la,y,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,M,N,h.q.hv.1,R,B,A,ut,av,Q,J,I,hg,high.eq,la,y,t,x,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·linarith only[lev,M,N,A,D,ut,av,Q,J,I,hg,high.eq,high.w2,la,y,t,x,s0x,s1x]
     ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,M,N,B,h.so,A,uv,av,cm,J,I,high.eq,la,y,t,x,s0x,s3x,s3x1]
       ·linarith only[lev,M,N,B,A,ut,Q,cm,J,I,high.eq,la,y,t,x,s0x,s2x,s3x,s3x2]
       ·linarith only[lev,M,N,B,A,ut,av,Q,cm,J,I,high.eq,la,y,t,x,s0x,s2x,s3x]
       ·linarith only[lev,M,N,h.so,A,ut,av,Q,J,I,high.eq,lm,la,y,t,x,s0x,s3x1,s3x3]
       ·linarith only[lev,M,N,h.so,A,ut,av,Q,J,I,high.eq,lm,la,y,t,x,s0x,s3x1,s3x3]
      ·have s2x6:1≤e:=by have:=M;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[lev,M,N,B,A,ut,av,Q,J,I,hg,high.eq,la,y,t,x,s2x1,s2x3,s3x]
       ·linarith only[lev,M,N,B,A,D,ut,uv,cm,F,J,I,high.eq,lm,la,y,t,x,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,N,R,B,A,av,cm,J,K,high.w2,high.w5,lm,la,g,y,t,l,s0x,s0x1]
    ·linarith only[lev,h.bi,h.q.hv.2,R,A,ut,av,cm,J,K,high.eq,high.w2,g,y,t,l,s0x1,s0x2,s0x3]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2x|s2x
      ·linarith only[lev,h.bi,R,B,D,av,cm,J,K,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x3,s2x]
      ·linarith only[lev,M,h.bi,B,ut,cm,F,J,K,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s2x]
     ·have s1x6:1≤e:=by have:=M;omega
      linarith only[lev,M,h.bi,B,ut,cm,J,K,high.eq,high.w2,high.w5,g,y,t,l,s0x3,s1x,s1x1,s1x5]
    ·linarith only[lev,R,A,ut,av,cm,J,K,high.w2,high.w5,lm,la,g,y,t,l,s0x2,s0x3,s0x4]
    ·linarith only[lev,N,R,A,ut,av,cm,J,K,high.w2,high.w5,lm,la,g,y,t,l,s0x2,s0x3]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,N,B,A,D,ut,av,cm,F,J,I,K,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,N,B,A,D,ut,av,cm,F,J,I,K,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,N,R,B,A,D,uv,ue,F,J,I,K,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,N,R,B,A,D,uv,ue,F,J,I,K,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,R,B,A,D,uv,ue,cm,F,J,I,K,high.eq,high.w2,lm,la,cg,y]
theorem rF32y60p2:Rules53 .f 32 ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,B,J,A,un,D,I,ezr,erz,kz,kwz,t,l,y]
  ·linarith only[lev,B,J,h.q.he.1,A,un,yn,D,I,F,ezr,erz,kz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[lev,B,J,ut,uv,uk,D,I,F,ez,kz,kwz,low,y,s0x]
   ·rcases h.zeros60 with ⟨s1x,s1x1⟩|⟨s1x,s1x1⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩
    ·rcases h.fix with s2x|⟨s2x,s2x1,s2x2⟩
     ·linarith only[lev,B,J,h.so,uv,D,I,F,ez,kz,kwz,y,s0x,s1x,s2x]
     ·linarith only[lev,B,J,h.so,uv,uk,D,I,F,ez,kwz,y,s0x,s1x,s2x1]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·linarith only[lev,B,h.so,ut,uv,uk,D,I,F,ez,kz,kwz,y,s0x,s2x]
     ·linarith only[lev,B,J,ut,uv,uk,D,I,F,ez,kz,y,s0x,s1x,s2x1]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,F,I,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
   ·linarith only[lev,I,h.q.hv.2,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,F,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B]
   ·linarith only[lev,F,I,J,A,un,uv,yn,cm,K,D,gr,her,a1,l,y,B]
   ·linarith only[lev,F,I,h.q.hv.2,J,A,uv,yn,cm,K,D,ie,gr,her,a1,y,B]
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
    ·linarith only[lev,I,F,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,t,l,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
     ·linarith only[lev,I,F,B,J,A,ut,uv,N,K,hg,hk,lmu,t,y,s0x,s1x]
     ·linarith only[lev,D,I,F,J,A,uv,cm,K,ie,hk,lmu,l,y,g,s0x,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,I,F,re,J,A,ut,ue,cm,K,hk,rv,l,y,g,s0x]
    ·have s0x6:1≤e:=by have:=D;omega
     have s0x7:=hv s0x
     rcases splitGap53 h.q.hp (by decide) (0) with s1x|s1x
     ·linarith only[lev,D,I,B,J,ut,uv,cm,K,hk,rv,l,y,g,s0x7,s1x]
     ·linarith only[lev,D,I,F,B,J,A,uv,cm,K,hk,rv,l,y,g,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,D,I,Q,B,J,A,uv,N,cm,K,hs,rv,hL,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,D,I,F,B,J,A,uv,cm,K,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,K,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,I,F,re,J,A,ut,ue,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=D;omega
       have s3x7:=hv s3x
       rcases splitGap53 h.q.hp (by decide) (0) with s4x|s4x
       ·linarith only[lev,D,I,B,J,ut,uv,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x7,s4x]
       ·linarith only[lev,D,I,F,B,J,A,uv,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hv.2
  have K:=h.q.hc
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
  have R:=h.vCases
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
   ·linarith only[lev,N,J,h.q.ha,B,A,uv,K,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,N,J,B,M,A,uv,K,I,F,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,N,B,M,A,uv,ue,K,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,D,N,J,h.q.ha,B,A,uv,K,I,F,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,D,N,B,M,A,un,uv,K,I,hg,high.eq,high.w2,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,N,J,h.q.ha,B,M,ut,av,K,I,F,hg,high.eq,la,y,t,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[lev,D,N,M,A,av,K,I,F,hg,ie,high.eq,la,y,t,s1x,s2x]
      ·linarith only[lev,D,M,A,uv,K,cm,I,F,ie,high.eq,high.w2,la,y,t,s1x,s2x]
     ·rcases R with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,D,Q,M,uv,av,K,I,F,hg,high.eq,la,y,t,s0x,s2x,s3x]
       ·linarith only[lev,D,N,M,ut,av,K,I,F,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith only[lev,D,N,M,ut,av,K,I,F,high.eq,la,y,t,s0x,s2x,s3x,s3x2]
       ·linarith only[lev,D,M,ut,av,K,I,F,high.eq,high.w2,la,y,t,s0x,s1x,s2x,s3x1]
       ·linarith only[lev,D,M,ut,av,K,I,F,high.eq,high.w2,la,y,t,s0x,s1x,s2x,s3x1]
      ·have s2x6:1≤e:=by have:=D;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[lev,N,J,B,A,uv,K,I,F,hg,high.eq,la,y,t,s2x1,s2x3,s3x]
       ·linarith only[lev,D,Q,M,A,un,uv,cm,I,F,ie,high.eq,la,g,y,t,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith only[lev,D,Q,B,uv,av,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·linarith only[lev,Q,J,B,uv,av,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1]
    ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,Q,J,ut,av,cm,I,ie,high.eq,high.w2,la,g,y,t,l,s0x2,s1x]
     ·have s1x6:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,B,ut,cm,I,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5]
    ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,Q,B,ut,av,cm,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·have s1x6:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,B,ut,cm,I,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5]
    ·linarith only[lev,Q,J,ut,cm,I,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
    ·linarith only[lev,Q,J,ut,cm,I,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,Q,B,M,A,uv,cm,I,F,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,D,Q,B,M,A,uv,cm,I,F,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,N,J,B,M,A,uv,ue,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,N,J,B,M,A,uv,ue,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,B,re,M,A,uv,ue,K,I,F,high.eq,hw,high.w2,la,cg,y]
theorem rF32a62p0:Rules53 .f 32 ⟨589401,565942,-545412,150000,301035,-331231,-51152,4,93878,140533,8217,116683,-212458,12,13599,530,5216⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.he.2
  have M:=h.bi
  have N:=h.q.hi
  have Q:=h.pay.floor
  have R:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,J,M,N,h.so,ue,yn,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[A,D,F,I,J,M,h.q.hr,h.q.hs,h.limit,re,ur,yn,ezr,erz,az,t,y,s0x,s0x1]
   ·linarith only[A,D,F,I,J,M,h.q.hr,h.q.hs,h.limit,re,ut,yn,rb,lev,ezr,erz,t,y,s0x1]
   ·linarith only[A,D,F,I,J,M,h.q.hr,h.limit,re,ut,ur,yn,rb,lev,erz,az,t,y,s0x3]
   ·linarith only[B,D,F,I,J,M,R,h.q.hr,h.limit,re,ur,yn,rb,lev,ezr,erz,t,y,s0x3]
   ·linarith only[D,F,I,J,M,h.q.hr,h.q.hs,re,ut,yn,rb,lev,ezr,erz,az,t,y,s0x2,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[B,D,F,I,J,M,h.q.hv.2,h.limit,un,ay,rb,lev,ez,ezr,erz,t,y,s0x3,s1x]
    ·linarith only[D,F,I,J,M,h.q.hs,h.so,h.limit,re,yn,rb,lev,ezr,erz,t,y,s0x3,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·linarith only[B,D,F,I,J,M,N,h.limit,un,ay,lev,ezr,erz,t,y,s0x3,s1x,s2x,s3x]
      ·linarith only[B,D,F,I,J,M,h.limit,re,ut,ue,ay,lev,ezr,erz,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[A,D,F,I,J,M,h.limit,re,ut,ue,yn,rb,lev,erz,t,y,s0x3,s1x,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[B,D,F,I,J,M,h.limit,re,ut,ay,rb,lev,ez,ezr,erz,t,y,s0x3,s1x]
    ·linarith only[D,F,I,J,M,h.q.hs,h.so,h.limit,re,yn,rb,lev,ezr,erz,t,y,s0x3,s1x,s1x1]
    ·linarith only[B,D,F,I,J,M,R,h.limit,re,ue,yn,rb,lev,ezr,erz,t,y,s0x3,s1x]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[A,D,F,I,J,K,N,h.so,ut,av,uk,ay,lev,ez,kz,kwz,y,low,s0x]
   ·rcases h.zeros60 with ⟨s1x,s1x1⟩|⟨s1x,s1x1⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩
    ·linarith only[A,D,F,I,J,K,M,N,av,uk,yn,lev,ez,kz,kwz,y,s0x,s1x,s1x1]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s3x|s3x
      ·linarith only[A,D,F,I,J,K,Q,h.so,ut,av,uk,ay,lev,ez,kz,kwz,y,s0x,s3x]
      ·linarith only[A,D,F,I,J,N,Q,h.so,ut,av,ay,lev,ez,kz,y,s0x,s1x,s2x,s3x]
     ·linarith only[A,D,F,I,J,M,N,h.so,ut,av,ay,lev,ez,kwz,y,s0x,s1x,s2x,s2x1]
    ·linarith only[D,F,I,J,K,Q,h.q.hs,h.so,ut,av,yn,lev,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[D,F,I,J,K,Q,h.q.hs,h.so,ut,av,yn,lev,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[D,F,I,J,K,Q,h.q.hs,h.so,ut,av,yn,lev,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[D,F,I,J,K,Q,h.q.hs,h.so,ut,yn,lev,ez,ezr,kz,kwz,y,s0x,s1x1,s1x3]
    ·linarith only[D,F,I,J,K,h.q.hs,h.so,ut,yn,rb,lev,ez,ezr,kz,kwz,y,s0x,s1x1,s1x3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.pay.pos
  have J:=h.q.ha
  have K:=h.q.hL
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[hg,A,B,D,F,I,J,K,M,N,h.q.hc,h.q.hs,h.so,av,yn,lev,her,lf,y,x]
   ·linarith only[hg,D,F,I,K,M,N,h.q.hc,h.q.hv.2,h.so,ut,uv,av,ue,ay,lev,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[ie,A,B,F,I,K,M,N,h.q.hi,h.so,ut,uv,av,yn,cm,lev,gr,her,t,y]
   ·linarith only[A,B,F,M,N,h.q.hv.2,h.so,ut,uv,av,ay,cm,lev,ef,gr,her,lf,y,a1,l]
   ·linarith only[A,B,F,K,M,N,h.q.hc,h.q.hi,h.so,ut,uv,av,yn,cm,lev,gr,her,lf,y,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.pay.floor
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.ha
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,I,J,K,N,Q,R,h.q.hs,av,yn,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[hg,hk,B,D,I,J,K,N,R,ut,av,ue,ay,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,J,K,N,Q,R,h.q.hs,re,av,yn,rb,lev,xmu,t,l,y,s0x]
    ·linarith only[hg,hk,B,D,I,J,K,N,R,ut,av,ue,yn,rb,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,J,K,N,Q,R,h.q.hs,re,av,yn,rb,lev,lmu,xmu,t,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
     ·linarith only[hg,hk,A,B,D,J,K,N,R,h.q.hv.2,ut,uv,yn,lev,lmu,xmu,t,y,s0x,s1x]
     ·linarith only[ie,hk,A,B,F,J,K,N,ut,uv,yn,cm,lev,lmu,g,l,x,y,s0x,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[hk,A,B,F,I,J,K,N,ut,av,ue,yn,cm,lev,rv,g,l,x,y,s0x]
    ·have s0x6:1≤e:=by have:=F;omega
     have s0x7:=hv s0x
     linarith only[hk,A,D,F,I,J,K,N,ut,ue,yn,cm,lev,rv,g,l,x,y,s0x1,s0x7]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[hs,hL,hX,A,B,D,J,K,N,Q,R,h.q.hs,re,av,yn,rb,lev,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[hk,B,D,I,J,K,N,ut,uv,av,ue,ay,cm,lev,rv,lmu,xmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[hk,B,D,J,K,N,re,ut,ue,yn,cm,rb,lev,rv,xmu,g,y,s1x,s1x1,s2x]
     ·linarith only[hk,hL,hX,B,D,J,K,N,re,ut,ue,yn,rb,lev,rv,g,y,s1x,s1x1,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[hk,A,B,F,I,J,K,N,ut,av,ue,yn,lev,rv,xmu,y,s0x,s1x,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=F;omega
       have s3x7:=hv s3x
       linarith only[hk,A,B,D,I,J,K,N,ut,ue,yn,lev,rv,xmu,y,s1x,s1x1,s2x,s2x1,s3x1,s3x7]
     ·linarith only[hk,hX,B,D,J,K,N,h.q.hL,re,ut,ue,yn,cm,rb,lev,rv,y,s1x,s1x1,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.pay.pole.1
  have F:=h.pay.floor
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.q.hc
  have R:=h.q.ha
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
   ·linarith only[A,B,D,J,N,Q,ut,av,yn,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,B,D,F,I,J,N,Q,ut,av,yn,lev,hg,lm,la,t,x,y,high.eq,high.w2]
   ·linarith only[A,B,D,F,J,K,N,Q,ut,av,yn,lev,lm,la,lb,t,l,y,high.eq,high.w2]
   ·linarith only[A,B,D,F,I,J,K,M,N,Q,R,ut,av,yn,lev,hg,la,t,y,high.eq]
   ·linarith only[A,B,D,F,J,N,Q,ut,av,yn,lev,hg,lm,la,t,l,x,y,high.eq,high.w2]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[A,B,I,J,M,N,Q,R,h.q.hv.1,ut,av,yn,lev,hg,la,t,x,y,s0x,high.eq]
    ·rcases step53 e 0 with s1x|s1x
     ·linarith only[A,D,I,J,M,N,Q,R,ut,av,yn,lev,hg,la,t,x,y,s0x,s1x,high.eq]
     ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[A,B,I,J,M,N,Q,h.so,av,ay,lev,lm,la,t,x,y,s0x,s3x,s3x1,high.eq]
       ·linarith only[A,I,J,M,N,Q,ut,av,yn,cm,lev,la,t,x,y,s0x,s1x,s2x,s3x,high.eq]
       ·linarith only[A,F,I,J,M,N,Q,ut,av,yn,lev,hg,la,t,x,y,s0x,s2x,s3x2,high.eq]
       ·linarith only[A,I,J,N,Q,h.so,ut,av,yn,lev,hg,lm,la,t,x,y,s0x,s1x,s3x1,high.w2]
       ·linarith only[A,I,J,N,Q,h.so,ut,av,yn,lev,hg,lm,la,t,x,y,s0x,s1x,s3x1,high.w2]
      ·have s2x6:1≤e:=by have:=M;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[A,B,I,J,M,N,Q,ut,av,yn,lev,hg,la,t,x,y,s2x1,s2x3,s3x,high.eq]
       ·linarith only[A,F,I,J,N,h.so,ut,av,yn,cm,lev,la,t,x,y,s2x1,s2x3,s3x,high.eq,high.w2]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[A,F,J,K,N,R,av,yn,cm,lev,lm,la,g,t,l,y,s0x,s0x1,high.w2,high.w5]
    ·linarith only[D,J,K,M,h.bi,ut,av,yn,cm,lev,lm,g,t,l,y,s0x2,s0x3,high.eq,high.w2,high.w5]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2x|s2x
      ·linarith only[B,D,J,K,h.bi,ut,av,yn,cm,lev,lm,g,t,l,y,s0x3,s2x,high.eq,high.w2,high.w5]
      ·linarith only[B,J,K,M,h.bi,ut,av,ay,cm,lev,lm,g,t,l,y,s0x3,s1x,s2x,high.w2,high.w5]
     ·have s1x6:1≤e:=by have:=M;omega
      linarith only[B,J,K,M,h.bi,ut,av,ay,cm,lev,g,t,l,y,s0x3,s1x,s1x1,high.eq,high.w2,high.w5]
    ·linarith only[A,J,K,R,h.bi,ut,av,yn,cm,lev,lm,la,g,t,l,y,s0x3,s0x4,high.w2,high.w5]
    ·linarith only[A,J,K,R,h.bi,ut,av,yn,cm,lev,lm,la,g,t,l,y,s0x3,s0x4,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[A,B,D,F,I,J,K,N,ut,av,yn,cm,lev,lm,la,g,t,y7,high.w2,high.w5]
    ·linarith only[A,B,D,F,I,J,K,N,ut,av,yn,cm,lev,lm,la,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[A,B,I,J,K,N,h.so,re,ut,ue,yn,lev,lm,la,lb,g,cg,y,high.eq,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[A,B,I,J,K,N,re,ut,av,ue,yn,lev,lm,la,lb,g,cg,y,high.eq,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,B,I,J,K,N,h.so,re,ut,ue,yn,cm,lev,lm,la,lb,cg,y,high.eq,high.w2]
theorem rF32a62p1:Rules53 .f 32 ⟨67943352,66191940,-52952906,15138589,32999513,-38800935,-5081515,0,9913273,0,1000000,11759022,-22682806,0,1404569,118982,561235⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.he.2
  have M:=h.bi
  have N:=h.q.hi
  have Q:=h.pay.floor
  have R:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,M,N,h.so,ue,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[A,D,F,I,M,h.q.hr,h.q.hs,h.limit,re,ur,ezr,erz,az,t,y,s0x,s0x1]
   ·linarith only[A,D,F,I,M,Q,h.limit,re,ut,ue,rb,lev,ezr,erz,t,y,s0x1]
   ·linarith only[A,D,F,I,M,h.q.hr,h.limit,re,ut,ur,rb,lev,erz,az,t,y,s0x3]
   ·linarith only[B,D,F,I,M,R,h.limit,re,ur,ue,yn,rb,lev,ezr,erz,t,y,s0x3]
   ·linarith only[D,F,I,M,h.q.hr,h.q.hs,re,ut,rb,lev,ezr,erz,az,t,y,s0x2,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[B,D,F,I,M,Q,h.limit,re,rb,lev,ez,ezr,erz,t,y,s0x3,s1x]
    ·linarith only[D,F,I,M,h.q.hs,h.limit,re,ue,rb,lev,ezr,erz,t,y,s0x3,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·linarith only[B,D,F,I,M,N,h.limit,un,lev,ezr,erz,t,y,s0x3,s1x,s2x,s3x]
      ·linarith only[D,F,I,M,h.q.hv.1,h.limit,re,ut,ue,lev,ezr,erz,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[A,D,F,I,M,h.limit,re,ut,ue,rb,lev,erz,t,y,s0x3,s1x,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[B,D,F,I,M,h.limit,re,ut,rb,lev,ez,ezr,erz,t,y,s0x3,s1x]
    ·linarith only[D,F,I,M,h.q.hs,h.limit,re,ur,rb,lev,ezr,erz,t,y,s0x3,s1x,s1x1]
    ·linarith only[B,D,F,I,M,h.limit,re,ut,ue,rb,lev,ezr,erz,t,y,s0x3,s1x]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[A,D,F,I,K,N,h.so,ut,uk,lev,ez,kz,kwz,y,low,s0x]
   ·rcases h.zeros60 with ⟨s1x,s1x1⟩|⟨s1x,s1x1⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩
    ·linarith only[A,D,F,I,K,M,N,av,uk,lev,ez,kz,kwz,y,s0x,s1x,s1x1]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s3x|s3x
      ·linarith only[A,D,F,I,K,Q,h.so,ut,av,uk,lev,ez,kz,kwz,y,s0x,s3x]
      ·linarith only[A,D,F,I,N,Q,h.so,ut,av,lev,ez,kz,y,s0x,s1x,s2x,s3x]
     ·linarith only[A,D,F,I,M,N,h.so,ut,lev,ez,kwz,y,s0x,s1x,s2x,s2x1]
    ·linarith only[D,F,I,K,Q,h.q.hs,h.so,ut,av,lev,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[D,F,I,K,Q,h.q.hs,h.so,ut,av,lev,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[D,F,I,K,Q,h.q.hs,h.so,ut,av,lev,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[D,F,I,K,Q,h.q.hs,h.so,ut,lev,ez,ezr,kz,kwz,y,s0x,s1x1,s1x3]
    ·linarith only[D,F,I,K,h.q.hs,h.so,ut,rb,lev,ez,ezr,kz,kwz,y,s0x,s1x1,s1x3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.pay.pos
  have J:=h.q.ha
  have K:=h.q.hL
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[hg,A,B,D,F,I,J,K,M,h.q.hc,h.q.hs,h.so,av,lev,her,lf,y,x]
   ·linarith only[hg,D,F,I,K,M,h.q.hc,h.q.hv.2,h.so,ut,uv,ue,lev,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[A,B,D,F,K,M,h.q.hi,h.so,ut,uv,av,cm,lev,gr,her,lf,t,y]
   ·linarith only[A,B,D,F,M,h.q.hi,ut,uv,av,cm,lev,ef,gr,her,lf,y,a1,l]
   ·linarith only[A,B,D,F,K,M,h.q.hv.2,ut,uv,av,cm,lev,ef,gr,her,lf,y,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.pay.floor
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.ha
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,I,J,K,Q,R,h.q.hs,av,rb,lev,lmu,xmu,t,y,s0x]
    ·linarith only[hg,hk,B,D,I,J,K,R,ut,av,ue,rb,lev,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,J,K,Q,R,h.q.hs,re,av,rb,lev,xmu,t,l,y,s0x]
    ·linarith only[hg,hk,B,D,I,J,K,R,ut,av,ue,rb,lev,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[hg,hs,A,B,D,J,K,Q,R,h.q.hs,re,av,rb,lev,lmu,xmu,t,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
     ·linarith only[hg,hk,A,B,D,J,K,R,h.q.hv.2,ut,uv,lev,lmu,xmu,t,y,s0x,s1x]
     ·linarith only[hk,A,B,D,F,I,J,K,ut,uv,av,cm,lev,g,l,x,y,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[hk,A,B,D,F,I,J,K,Q,re,ue,cm,lev,g,l,x,y,s0x]
    ·have s0x6:1≤e:=by have:=F;omega
     have s0x7:=hv s0x
     linarith only[hk,B,D,F,I,J,K,ut,av,ue,cm,lev,rv,g,l,x,y,s0x7]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[hs,hL,hX,A,B,D,J,K,Q,R,h.q.hs,re,av,rb,lev,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[hk,B,D,I,J,K,ut,uv,av,ue,cm,lev,rv,lmu,xmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[hk,B,D,J,K,re,ut,ue,cm,rb,lev,rv,xmu,g,y,s1x,s1x1,s2x]
     ·linarith only[hk,hL,hX,B,D,J,K,re,ut,ue,rb,lev,rv,g,y,s1x,s1x1,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[hk,A,B,D,F,I,J,K,Q,re,ue,lev,xmu,y,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=F;omega
       have s3x7:=hv s3x
       linarith only[hk,B,D,F,I,J,K,ut,av,ue,lev,rv,xmu,y,s1x,s1x1,s2x,s2x1,s3x7]
     ·linarith only[hk,hX,B,D,J,K,h.q.hL,re,ut,ue,cm,rb,lev,rv,y,s1x,s1x1,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.pay.pole.1
  have F:=h.pay.floor
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.q.hc
  have R:=h.q.ha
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
   ·linarith only[A,B,D,N,Q,ut,av,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,B,D,F,I,N,Q,ut,av,lev,hg,lm,la,t,x,y,high.eq,high.w2]
   ·linarith only[A,B,D,F,K,N,Q,ut,av,lev,hg,lm,la,t,l,y,high.eq,high.w2]
   ·linarith only[A,B,F,I,K,M,N,Q,R,h.q.hv.1,ut,av,lev,hg,la,t,y,high.eq]
   ·linarith only[A,B,D,F,N,Q,ut,av,lev,hg,lm,la,t,l,x,y,high.eq,high.w2]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[A,B,I,M,N,Q,R,h.q.hv.1,ut,av,lev,hg,la,t,x,y,s0x,high.eq]
    ·rcases step53 e 0 with s1x|s1x
     ·linarith only[A,F,I,M,N,Q,ut,av,lev,hg,lm,la,t,x,y,s0x,s1x,high.eq]
     ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[A,B,I,M,N,Q,h.so,av,lev,lm,la,t,x,y,s0x,s3x,s3x1,high.eq]
       ·linarith only[A,B,I,M,N,Q,ut,av,cm,lev,la,t,x,y,s0x,s2x,s3x,high.eq]
       ·linarith only[A,B,I,M,N,Q,ut,av,lev,hg,la,t,x,y,s0x,s2x,s3x2,high.eq]
       ·linarith only[A,I,N,Q,h.so,ut,av,lev,hg,lm,la,x,y,s0x,s3x1,s3x2,high.w2,high.w5]
       ·linarith only[A,I,N,Q,h.so,ut,av,lev,hg,lm,la,x,y,s0x,s3x1,s3x2,high.w2,high.w5]
      ·have s2x6:1≤e:=by have:=M;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[A,B,I,M,N,Q,ut,av,lev,hg,la,t,x,y,s0x,s2x1,s2x3,high.eq]
       ·linarith only[A,B,F,I,N,h.so,ut,av,cm,lev,lm,la,t,x,y,s3x,high.eq,high.w2]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[A,B,K,N,R,av,cm,lev,lm,la,g,t,l,y,s0x,s0x1,high.w2,high.w5]
    ·linarith only[K,R,h.q.hv.2,h.bi,ut,av,cm,lev,g,t,l,y,s0x1,s0x2,s0x3,high.eq,high.w2,high.w5]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2x|s2x
      ·linarith only[B,D,K,M,R,h.bi,av,cm,lev,lm,g,t,l,y,s0x3,s2x,high.eq,high.w2]
      ·linarith only[B,K,M,h.bi,ut,av,cm,lev,lm,g,t,l,y,s0x3,s1x,s2x,high.w2,high.w5]
     ·have s1x6:1≤e:=by have:=M;omega
      linarith only[B,K,M,h.bi,ut,av,cm,lev,g,t,l,y,s0x3,s1x,s1x1,high.eq,high.w2,high.w5]
    ·linarith only[A,D,F,K,R,av,cm,lev,lm,la,g,t,l,y,s0x2,s0x3,high.w2,high.w5]
    ·linarith only[A,D,F,K,R,av,cm,lev,lm,la,g,t,l,y,s0x2,s0x3,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[A,B,D,F,I,K,N,ut,av,cm,lev,lm,la,g,t,y7,high.w2,high.w5]
    ·linarith only[A,B,D,F,I,K,N,ut,av,cm,lev,lm,la,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[A,B,I,K,N,h.so,re,ut,ue,lev,lm,la,lb,g,cg,y,high.eq,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[A,B,I,K,N,re,ut,av,ue,lev,lm,la,lb,g,cg,y,high.eq,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,B,I,K,N,h.so,re,ut,ue,cm,lev,lm,la,lb,cg,y,high.eq,high.w2]
