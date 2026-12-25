import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
