import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rP32y60p2score63:Rules53 .p 32 ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.he.1
  have N:=h.cz
  have Q:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,F,K,M,A,un,yn,D,N,ezr,erz,kz,l,x,y,B]
  ·linarith only[lev,F,K,Q,A,un,yn,D,ezr,erz,kz,t,l,x,qz,y,B]
  ·linarith only[lev,F,K,M,A,un,yn,D,N,I,J,ezr,erz,kz,t,y,B]
  ·linarith only[lev,F,K,M,A,un,yn,D,I,J,ezr,erz,kz,t,qz,y,B]
  ·linarith only[lev,K,Q,M,A,un,uv,yn,D,N,I,J,erz,kz,t,y,B]
  ·linarith only[lev,F,K,A,un,D,N,I,ez,ezr,erz,kz,kwz,t,x,y]
  ·linarith only[lev,F,K,Q,A,un,yn,D,I,J,ezr,erz,kz,t,qz,y,B]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0x|s0x
   ·linarith only[lev,F,K,ut,uv,uk,D,N,I,J,ez,kz,kwz,t,y,s0x]
   ·rcases h.neg hz with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,F,K,A,ut,uv,D,N,I,J,ez,kz,t,y,s0x,s1x]
    ·linarith only[lev,F,K,ut,uv,D,N,I,J,ez,kz,t,y,s0x,s1x,s1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hX
  have F:=h.oddLimit
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.bi
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,N,h.q.hK,Q,A,un,uv,yn,I,cm,M,J,D,her,y,F,s0x]
   ·linarith only[lev,B,N,h.q.ha,Q,A,un,uv,ue,yn,cm,M,J,D,her,t,y,F,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,N,K,Q,A,uv,yn,I,cm,M,J,D,her,j,y,F,s0x]
   ·linarith only[lev,B,N,K,h.q.ha,Q,A,uv,yn,I,cm,M,J,D,her,j,y,F,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,N,K,Q,A,uv,yn,cm,M,J,D,her,t,l,y,F,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,B,N,Q,A,uv,ue,I,cm,M,D,ef,gr,her,l,y,s1x]
    ·have s1x6:1≤e:=by have:=B;omega
     rcases splitGap53 h.q.hp (by decide) (16) with s2x|s2x
     ·linarith only[lev,B,h.b0,h.q.he.2,Q,A,un,uv,I,M,D,hg,t,l,y,s0x,s1x1,s2x]
     ·linarith only[lev,B,N,Q,A,un,uv,I,cm,M,D,her,t,l,y,s0x,s1x1,s2x]
  ·linarith only[lev,B,N,K,A,uv,cm,M,J,D,ie,hw,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hv.2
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
    ·linarith only[lev,D,F,N,Q,B,I,A,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0x]
    ·linarith only[lev,D,F,B,I,A,un,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,F,N,Q,B,I,A,uv,K,J,hg,hs,rv,xmu,t,l,y,s0x]
    ·linarith only[lev,D,F,N,B,I,A,uv,K,J,hg,hs,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,cm,J,hs,rv,hL,lmu,x,y,g,s0x]
    ·linarith only[lev,D,F,N,B,I,A,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0x]
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,D,F,I,A,un,ue,cm,J,hs,rv,hL,l,x,y,g,s1x]
     ·have s1x6:1≤e:=by have:=D;omega
      have s1x7:=hv s1x
      rcases splitGap53 h.q.hp (by decide) (0) with s2x|s2x
      ·linarith only[lev,D,F,B,I,ut,uv,cm,J,hs,rv,l,x,y,g,s1x7,s2x]
      ·linarith only[lev,D,F,B,I,A,un,uv,cm,J,hs,rv,l,x,y,g,s2x]
    ·linarith only[lev,D,F,B,I,A,ue,cm,J,hs,rv,hL,l,x,y,g,s0x,s0x1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,D,F,Q,B,I,A,un,uv,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0x]
   ·linarith only[lev,D,F,B,I,A,un,uv,cm,J,hs,rv,hX,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hL
  have D:=h.q.hi
  have F:=h.q.he.2
  have I:=h.q.hv.2
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.b0
  have R:=h.vCases
  have S:=h.bi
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
   ·linarith only[lev,Q,I,F,N,A,uv,M,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,Q,I,F,N,A,uv,M,J,B,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,Q,I,N,A,uv,M,J,K,hg,ie,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,D,Q,I,N,A,uv,M,J,B,K,hg,ie,high.eq,high.w2,la,y,t]
   ·linarith only[lev,Q,I,N,A,un,uv,M,J,hg,ie,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,Q,I,h.q.ha,F,N,ut,av,M,J,B,hg,high.eq,la,y,t,x,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[lev,D,Q,N,A,av,M,J,B,hg,ie,high.eq,la,y,t,x,s1x,s2x]
      ·linarith only[lev,D,Q,N,A,uv,cm,J,B,ie,high.eq,high.w2,la,y,t,x,s1x,s2x]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2x|s2x
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·rcases h.fix with s4x|⟨s4x,s4x1,s4x2⟩
        ·linarith only[lev,D,Q,I,F,N,uv,M,J,B,hg,high.eq,high.w2,la,y,x,s3x,s4x]
        ·linarith only[lev,D,Q,N,av,M,J,B,high.eq,high.w2,la,y,t,x,s0x,s1x,s3x,s4x1]
       ·rcases splitGap53 h.q.hp (by decide) (11) with s4x|s4x
        ·rcases R with s5x|⟨s5x,s5x1,s5x2,s5x3,s5x4,s5x5⟩
         ·linarith only[lev,D,Q,N,ut,av,M,J,B,high.eq,la,y,t,x,s0x,s1x,s3x,s5x]
         ·have s5x6:1≤e:=by have:=D;omega
          linarith only[lev,Q,I,F,A,uv,M,J,B,hg,high.eq,la,y,t,x,s4x,s5x1,s5x3]
        ·linarith only[lev,D,S,N,A,un,uv,cm,J,B,ie,high.eq,la,g,y,t,x,s4x]
       ·linarith only[lev,Q,I,F,N,A,uv,M,J,B,hg,high.eq,la,y,t,x,s0x,s3x2]
       ·linarith only[lev,D,N,ut,av,M,J,B,hg,high.eq,high.w2,la,y,t,x,s0x,s1x,s3x1]
       ·linarith only[lev,D,N,ut,av,M,J,B,hg,high.eq,high.w2,la,y,t,x,s0x,s1x,s3x1]
      ·rcases R with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
       ·linarith only[lev,D,N,ut,av,ya,M,J,B,high.eq,high.w2,la,y,t,x,s0x,s1x,s2x,s3x]
       ·have s3x6:1≤e:=by have:=D;omega
        linarith only[lev,Q,I,N,A,un,uv,ya,M,J,B,hg,high.eq,la,y,t,x,s2x,s3x1]
   ·linarith only[lev,D,S,F,N,ut,uv,cm,J,K,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
      ·linarith only[lev,D,S,I,F,uv,cm,J,B,K,high.w2,high.w5,g,y7,eq7,s0x,s1x]
      ·linarith only[lev,S,I,F,av,cm,J,B,K,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s1x1]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,D,S,ut,av,cm,J,B,K,high.eq,high.w2,lm,g,y7,eq7,s0x,s0x2,s1x]
      ·have s1x6:1≤e:=by have:=D;omega
       linarith only[lev,D,S,F,ut,cm,J,B,K,high.eq,high.w2,g,y7,eq7,s0x2,s1x,s1x1,s1x5]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,S,F,ut,av,cm,J,B,K,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s1x]
      ·have s1x6:1≤e:=by have:=D;omega
       linarith only[lev,D,S,F,ut,cm,J,B,K,high.eq,high.w2,high.w5,g,y7,eq7,s1x,s1x1,s1x5]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,S,I,ut,cm,J,B,K,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s0x2,s1x]
      ·have s1x6:1≤e:=by have:=D;omega
       linarith only[lev,S,ut,cm,J,B,K,high.eq,high.w2,high.w5,g,y7,eq7,s0x2,s1x,s1x1,s1x5,s1x6]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,S,I,ut,cm,J,B,K,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0x,s0x2,s1x]
      ·have s1x6:1≤e:=by have:=D;omega
       linarith only[lev,S,ut,cm,J,B,K,high.eq,high.w2,high.w5,g,y7,eq7,s0x2,s1x,s1x1,s1x5,s1x6]
    ·linarith only[lev,D,S,F,N,A,un,uv,cm,J,B,K,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·linarith only[lev,D,Q,I,F,N,A,uv,J,B,K,high.eq,high.w2,la,g,cg,y,s0x]
   ·linarith only[lev,D,Q,I,F,N,A,uv,J,K,high.eq,high.w2,la,g,cg,y,s0x,s0x2]
   ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,S,I,F,ut,av,J,B,K,high.w2,high.w5,lm,la,g,cg,y,s0x,s1x]
    ·have s1x6:1≤e:=by have:=D;omega
     linarith only[lev,D,S,F,ut,J,B,K,high.eq,high.w2,g,cg,y,s0x,s1x,s1x1,s1x3,s1x5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[lev,D,Q,I,F,N,A,uv,J,B,K,high.eq,high.w2,la,g,cg,y,s0x]
   ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,Q,F,N,ut,uv,av,J,high.w2,high.w5,lm,la,g,cg,y,s0x2,s0x3,s1x]
    ·have s1x6:1≤e:=by have:=D;omega
     linarith only[lev,D,S,F,ut,cm,J,high.eq,high.w2,g,y,s0x,s0x2,s0x3,s1x,s1x1,s1x3,s1x5]
   ·linarith only[lev,D,S,F,N,ut,uv,cm,J,B,K,high.w2,high.w5,lm,la,g,y,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,Q,F,N,A,uv,ue,cm,J,B,K,high.eq,hw,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
