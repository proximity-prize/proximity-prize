import ProximityPrize.SubmissionBinaryLower.JoinPrices73moreae306400
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF6463x64
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.PointP3263
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rP32y60p2:Rules53 .p 32 ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩:=by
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
  ·linarith only[F,K,M,A,un,yn,D,N,ezr,erz,kz,l,x,y,B]
  ·linarith only[lev,F,K,A,un,yn,D,ezr,erz,kz,t,l,x,qz,y,B]
  ·linarith only[lev,F,K,M,A,un,yn,D,N,I,J,ezr,erz,t,y,B]
  ·linarith only[lev,F,K,M,A,un,yn,D,I,J,ezr,erz,t,qz,y,B]
  ·linarith only[lev,K,Q,M,A,un,uv,yn,D,N,I,J,erz,t,y,B]
  ·linarith only[lev,F,K,A,un,D,N,I,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,F,K,A,un,yn,D,I,J,ezr,erz,kz,t,qz,y,B]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0x|s0x
   ·linarith only[lev,F,K,ut,uk,D,N,I,J,ez,kz,kwz,t,y,s0x]
   ·rcases h.neg hz with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,F,K,ut,uv,D,N,I,J,ez,kz,t,y,s0x,s1x]
    ·linarith only[lev,F,K,ut,uv,D,N,I,J,ez,kz,t,y,s1x,s1x1]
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
   ·linarith only[lev,B,N,h.q.hK,Q,A,un,uv,yn,I,M,J,D,her,y,F,s0x]
   ·linarith only[lev,B,N,h.q.ha,Q,A,un,uv,yn,cm,M,J,D,her,t,y,F,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,N,K,Q,A,uv,yn,I,M,J,D,her,j,y,F,s0x]
   ·linarith only[lev,B,N,K,h.q.ha,Q,A,uv,I,cm,M,J,D,her,j,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,N,K,Q,A,uv,yn,cm,M,D,her,t,l,y,F,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,B,N,Q,A,uv,I,cm,M,D,ef,gr,her,l,y,s1x]
    ·have s1x6:1≤e:=by have:=B;omega
     rcases splitGap53 h.q.hp (by decide) (16) with s2x|s2x
     ·linarith only[lev,h.b0,h.q.he.2,Q,A,un,uv,I,M,D,hg,t,l,y,s0x,s1x1,s2x]
     ·linarith only[lev,B,N,Q,A,un,uv,I,cm,M,D,t,l,y,s0x,s1x1,s2x]
  ·linarith only[lev,B,N,K,A,uv,cm,M,J,D,hw,ef,gr,her,t,y]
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
    ·linarith only[lev,D,F,N,Q,B,I,A,uv,K,J,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,F,B,I,A,un,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,F,N,Q,B,I,A,uv,K,J,hg,hs,xmu,t,l,y,s0x]
    ·linarith only[lev,D,F,N,B,I,A,uv,K,J,hg,hs,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,cm,J,hs,rv,lmu,x,y,g,s0x]
    ·linarith only[lev,D,F,N,B,I,A,uv,K,J,hg,hs,lmu,xmu,t,y,s0x]
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,D,F,I,A,un,ue,cm,J,hs,rv,l,x,y,g,s1x]
     ·have s1x6:1≤e:=by have:=D;omega
      have s1x7:=hv s1x
      rcases splitGap53 h.q.hp (by decide) (0) with s2x|s2x
      ·exfalso;linarith only[B,s1x7,s2x]
      ·linarith only[lev,D,F,I,A,un,uv,cm,J,hs,rv,l,x,y,g,s2x]
    ·linarith only[lev,D,F,B,I,ue,cm,J,hs,rv,l,x,y,g,s0x,s0x1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,D,F,Q,B,I,A,un,uv,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0x]
   ·linarith only[lev,D,F,B,I,A,un,uv,cm,J,hs,rv,lmu,xmu,g,y,s0x]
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
   ·linarith only[lev,Q,I,N,A,uv,M,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,Q,I,N,A,uv,M,J,B,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,Q,I,N,A,uv,M,J,K,hg,ie,high.eq,hw,la,y,t,l]
   ·linarith only[lev,D,Q,I,N,A,uv,M,J,B,K,hg,ie,high.eq,la,y,t]
   ·linarith only[lev,Q,I,N,A,un,uv,M,J,hg,ie,high.eq,la,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,Q,I,h.q.ha,F,N,ut,av,M,J,B,hg,high.eq,y,t,x,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[lev,Q,N,A,av,M,J,B,hg,ie,high.eq,la,y,t,x,s1x,s2x]
      ·linarith only[lev,D,Q,N,A,uv,cm,J,B,ie,high.eq,la,y,t,x,s1x,s2x]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2x|s2x
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·rcases h.fix with s4x|⟨s4x,s4x1,s4x2⟩
        ·exfalso;linarith only[s3x,s4x]
        ·linarith only[lev,D,Q,N,av,M,J,B,high.eq,la,y,t,x,s0x,s1x,s3x,s4x1]
       ·rcases splitGap53 h.q.hp (by decide) (11) with s4x|s4x
        ·rcases R with s5x|⟨s5x,s5x1,s5x2,s5x3,s5x4,s5x5⟩
         ·linarith only[lev,D,Q,N,ut,M,J,B,high.eq,la,y,t,x,s0x,s1x,s3x,s5x]
         ·have s5x6:1≤e:=by have:=D;omega
          exfalso;linarith only[lev,F,hg,high.eq,t,s4x,s5x1,s5x3]
        ·linarith only[lev,D,S,N,A,un,uv,cm,J,B,ie,g,y,t,x,s4x]
       ·linarith only[lev,Q,F,N,A,uv,M,J,B,hg,high.eq,la,y,t,x,s0x,s3x2]
       ·linarith only[lev,D,N,ut,av,M,J,B,hg,high.eq,high.w2,y,t,x,s0x,s1x,s3x1]
       ·linarith only[lev,D,N,ut,av,M,J,B,hg,high.eq,high.w2,y,t,x,s0x,s1x,s3x1]
      ·rcases R with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
       ·linarith only[lev,D,N,ut,av,ya,M,J,B,high.eq,la,y,t,x,s0x,s1x,s2x,s3x]
       ·have s3x6:1≤e:=by have:=D;omega
        exfalso;linarith only[ya,s2x,s3x1]
   ·linarith only[lev,D,S,F,N,ut,uv,cm,J,K,high.w2,high.w5,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
      ·exfalso;linarith only[s0x,s1x]
      ·linarith only[lev,S,I,F,av,cm,J,B,K,high.eq,high.w2,lm,g,y7,eq7,s0x,s1x1]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,S,ut,av,cm,J,B,K,high.eq,high.w2,lm,g,y7,eq7,s0x,s0x2,s1x]
      ·have s1x6:1≤e:=by have:=D;omega
       linarith only[lev,D,S,F,ut,cm,J,B,K,high.eq,high.w2,g,y7,eq7,s1x,s1x1,s1x5]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,S,F,ut,av,cm,J,B,K,high.eq,high.w2,lm,g,y7,eq7,s0x,s1x]
      ·have s1x6:1≤e:=by have:=D;omega
       linarith only[lev,D,S,F,ut,cm,J,B,K,high.eq,high.w2,g,y7,eq7,s1x,s1x1,s1x5]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,S,I,ut,cm,J,B,K,high.eq,high.w2,lm,g,y7,eq7,s0x,s0x2,s1x]
      ·have s1x6:1≤e:=by have:=D;omega
       linarith only[lev,S,ut,cm,J,B,K,high.eq,high.w2,g,y7,eq7,s0x2,s1x,s1x1,s1x5,s1x6]
     ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,S,I,ut,cm,J,B,K,high.eq,high.w2,lm,g,y7,eq7,s0x,s0x2,s1x]
      ·have s1x6:1≤e:=by have:=D;omega
       linarith only[lev,S,ut,cm,J,B,K,high.eq,high.w2,g,y7,eq7,s0x2,s1x,s1x1,s1x5,s1x6]
    ·linarith only[lev,D,S,F,A,un,uv,cm,J,B,K,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·linarith only[lev,D,Q,I,N,A,uv,J,B,K,high.eq,high.w2,la,g,cg,y,s0x]
   ·linarith only[lev,D,Q,I,N,A,uv,J,K,high.eq,high.w2,la,g,cg,y,s0x,s0x2]
   ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,S,I,F,ut,av,J,B,K,high.w2,high.w5,lm,g,cg,y,s0x,s1x]
    ·have s1x6:1≤e:=by have:=D;omega
     linarith only[lev,D,S,F,ut,J,B,K,high.eq,high.w2,g,cg,y,s0x,s1x,s1x1,s1x5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[lev,D,Q,I,N,A,uv,J,B,K,high.eq,high.w2,la,g,cg,y,s0x]
   ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,Q,F,N,ut,av,J,high.w2,high.w5,lm,la,g,cg,y,s0x2,s0x3,s1x]
    ·have s1x6:1≤e:=by have:=D;omega
     linarith only[lev,D,S,F,ut,cm,J,high.eq,high.w2,g,y,s0x,s0x2,s0x3,s1x,s1x1,s1x5]
   ·linarith only[lev,D,S,F,N,ut,uv,cm,J,B,K,high.w2,high.w5,g,y,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,Q,F,N,A,uv,ue,J,B,K,high.eq,hw,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseP32y60x423q0:Rules53 .p 32 ⟨3275035500,2773539577,-2668628273,1064955168,1119008856,-546596060,-739983691,0,128019346,5000,0,6000,-503663631,100,11174093,51152140,50919473⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.so,h.cz,re,un,ut,ezr,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.so,re,un,ut,ezr,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,un,ut,ezr,erz,hz.hw,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,cm,hg,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,cm,hg,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,un,ut,av,cm,hg,ef,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,re,ut,ur,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,re,ut,ue,cm,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (25) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (12) with d2x0|d2x0
      ·linarith only[h.q.he.2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (22) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,av,lm,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,um,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0]
       ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
        ·linarith only[d1x0,d3x0]
        ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,d0x0,d2x0,d4x0]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.w5,g0x0,wax0,wax1,d2x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax1,eq7,d0x0,d2x0,d4x0,d5x0,d6x0]
          ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,um,lm,high.w5,g0x0,wax0,wax1,d0x0,d2x0,d5x2,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,um,high.w5,g0x0,wax0,wax1,d0x0,d2x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1,d1x2,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,av,lm,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
theorem pay71PriceCaseP32y60x455q0:Rules53 .p 32 ⟨1933399889,1800386943,-1691291443,448730729,948587164,-1397301894,-460499907,0,153713378,1699873056,25421791,37457009,-378947661,100,2360968,36022828,43573551⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ue,erz,kwz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,uk,ue,erz,kwz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,av,ezr,erz,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,z0x0,z0x1,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x0,d1x0,d1x2,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.he.1,h.q.hv.2,z0x0,d0x0,d1x2,d3x0,vr,vw]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x0,d1x0,d1x2,d1x3,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.he.1,h.q.hv.2,z0x0,d0x0,d1x2,d3x0,vr,vw]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x0,d1x0,d1x2,d1x3,d2x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,z0x0,z0x1,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ezr,erz,z0x0,z0x1,z0x2]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d0x0,d1x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,ezr,erz,z0x0,z0x1,d1x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,uk,cm,hg,ie,gr,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ef,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,hL,hX,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1]
   ·rcases step53 r (25) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0,d3x0]
       ·rcases step53 k (19) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.b0,h.so,ie,wax0,d0x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax1,wax2,wax3,d0x0,d1x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d1x1,d1x2]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,lm,high.w2,g0x0,wax0,wax1,d1x1,d3x0]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases splitGap53 h.modT (by decide) (26) with d5x0|d5x0
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d3x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,eq7,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d3x0,d4x0,d6x0]
           ·rcases step53 T (110) with d7x0|d7x0
            ·rcases splitGap53 h.modT (by decide) (27) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,eq7,d1x1,d2x0,d3x0,d4x0,d6x0,d8x0]
             ·linarith only[un,d7x0,d8x0]
            ·rcases splitGap53 h.modT (by decide) (27) with d8x0|d8x0
             ·linarith only[d4x0,d7x0,d8x0]
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,d2x0,d3x0,d4x0,d6x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
          ·rcases step53 T (116) with d6x0|d6x0
           ·rcases splitGap53 h.modT (by decide) (28) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,um,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x0,d4x2,d5x0,d7x0]
            ·linarith only[d4x0,d6x0,d7x0]
           ·rcases step53 r (22) with d7x0|d7x0
            ·linarith only[h.q.hv.1,hg,ie,lm,d3x0,d4x2,d7x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x0,d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.modT (by decide) (26) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,um,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d2x0,d5x0,d6x0]
       ·linarith only[d0x0,d2x4]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,high.w2,g0x0,wax0,wax1,d0x0,d0x3,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x3,d1x0,d2x0,d2x1,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
       ·linarith only[d0x0,d2x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d3x0]
        ·linarith only[h.q.hi,high.eq,g0x0,d0x1,d0x2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x1,d2x2,d2x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem activeP32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have zrow307:=prices ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseP32x60x824⟩
  norm_num[Line53.total,Line53.offset] at zrow307
  have zrow308:=prices ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseP32x60x828p2r0⟩
  norm_num[Line53.total,Line53.offset] at zrow308
  have zrow35:=prices ⟨1911556461,1807671952,-1698183330,461997758,940991410,1402973168,-414035670,0,156487125,5000,25524905,37608918,-450570322,100,29357377,25780519,42634210⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashP32x68p95578096ce⟩
  norm_num[Line53.total,Line53.offset] at zrow35
  have zrow532:=prices ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_0_63⟩
  norm_num[Line53.total,Line53.offset] at zrow532
  have zrow76:=prices ⟨55502320,95342122,-143797368,34764203,37135081,-71898684,-20737866,0,2292444,64318174,0,5000000000,-20320583,20,1728489,518347,1975273⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP32variationi0b2x68⟩
  norm_num[Line53.total,Line53.offset] at zrow76
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p2:=prices ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have new0:=prices ⟨18466838,17542103,-16475698,4516708,9097062,-13613170,-4528209,0,1628981,24761639,247677,1459597,-3767358,0,139923,148368,460435⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointP32_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨19181473,17303765,-16250221,4554853,8873374,-13427627,-4021337,0,625702,50,244304,2232034,-3624190,701408,44617,101233,523679⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointP32_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have p71P32y60x423q0:=prices ⟨3275035500,2773539577,-2668628273,1064955168,1119008856,-546596060,-739983691,0,128019346,5000,0,6000,-503663631,100,11174093,51152140,50919473⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseP32y60x423q0⟩
    norm_num[Line53.total,Line53.offset] at p71P32y60x423q0
    linarith only[b.tn,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,fit65.volume,gate.crossFour68,band.cap,band.cc,band.xx,fee,p2,p71P32y60x423q0]
   ·rw[max_eq_right cut] at fee
    have p71P32y60x423q0:=prices ⟨3275035500,2773539577,-2668628273,1064955168,1119008856,-546596060,-739983691,0,128019346,5000,0,6000,-503663631,100,11174093,51152140,50919473⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseP32y60x423q0⟩
    norm_num[Line53.total,Line53.offset] at p71P32y60x423q0
    linarith only[b.tn,b.n0,b.n1,b.p10,b.p14,b.p15,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,gate.crossFour68,band.cap,band.cc,band.xx,fee,mn,p2,cut,p71P32y60x423q0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,p2,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p2,fee,cut]
  ·intro db0 dt0 du0 ix0; left
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.tn,gate.short41b,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,dt0,layer,zrow35,zrow76,zrow532]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,p2,new1,fee,layer]
    ·have paySB73P32x1018n0:=prices ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩ ⟨by decide,by decide,by decide,SB73P32x1018n0⟩
     norm_num[Line53.total,Line53.offset] at paySB73P32x1018n0
     linarith only[fee,zrow76,new0,new1,db0,dt0,du0,ix0,layer,gate.short41b,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r6,band.cc,band.xx,paySB73P32x1018n0]
   ·rw[max_eq_right cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.tn,gate.short41b,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cap,band.cc,band.xx,fee,mn,dt0,cut,layer,zrow35,zrow76,zrow532]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p2,new1,fee,cut,layer]
    ·have cc73:=band.cutAll73 (by decide)
     norm_num at cc73
     have paySB73P32x1018n0:=prices ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩ ⟨by decide,by decide,by decide,SB73P32x1018n0⟩
     norm_num[Line53.total,Line53.offset] at paySB73P32x1018n0
     linarith only[fee,zrow76,mn,new0,new1,db0,dt0,du0,cut,layer,gate.short41b,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,cc73,paySB73P32x1018n0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·left;rcases band.joint32x71 rfl with extra73_0a0|extra73_0a1|⟨extra73_0a2c0,extra73_0a2c1⟩|extra73_0a3
     ·linarith only[u0,fee,zrow35,jn,jt,jo,ln,lm,gm,failure,cut,gate.short41b,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.un,b.r6,band.cc,band.xx,band.cap,extra73_0a0]
     ·linarith only[layer,extra73_0a1]
     ·linarith only[u0,fee,zrow35,jn,jt,jo,ln,lm,gm,failure,cut,gate.short41b,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.un,b.r6,band.cc,band.xx,band.cap,extra73_0a2c0]
     ·linarith only[low,crs3,le,fee,zrow308,zrow76,new0,jn,jo,ln,gn,gm,failure,layer,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.ht,b.r6,band.cc,band.xx,extra73_0a3]
    ·left;linarith only[b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.op1,b.ht,b.r0,b.r4,b.r6,u0,band.cap,band.cc,band.xx,p2,new1,jn,ln,gn,gm,failure,fee,layer]
    ·rcases band.earlyLine32 rfl with mass70|mass70|mass70
     ·left;have paySB73P32x1018n0:=prices ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩ ⟨by decide,by decide,by decide,SB73P32x1018n0⟩
      norm_num[Line53.total,Line53.offset] at paySB73P32x1018n0
      linarith only[u0,fee,zrow307,jn,jo,ln,lm,failure,layer,mass70,gate.crossFour68,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.r6,band.cc,band.xx,paySB73P32x1018n0]
     ·right;right;left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.tn,b.ixn,b.r0,b.r6,band.cc,band.xx,u0,fee,mn,new1,jn,lm,gn,gm,failure,layer,gate.short41b,mass70,b.n0,b.p11,b.r4,jo,ln,jt]
     ·have p71P32y60x455q0:=prices ⟨1933399889,1800386943,-1691291443,448730729,948587164,-1397301894,-460499907,0,153713378,1699873056,25421791,37457009,-378947661,100,2360968,36022828,43573551⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseP32y60x455q0⟩
      norm_num[Line53.total,Line53.offset] at p71P32y60x455q0
      right;right;left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.tn,b.ixn,b.r0,b.r6,gate.short41b,band.cc,band.xx,u0,fee,mn,new1,jn,lm,gn,gm,failure,mass70,p71P32y60x455q0]
   ·rw[max_eq_right cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·left;have cc73:=band.cutAll73 (by decide)
     norm_num at cc73
     rcases band.joint32x71 rfl with extra73_0a0|extra73_0a1|⟨extra73_0a2c0,extra73_0a2c1⟩|extra73_0a3
     ·linarith only[crs3,u0,fee,zrow35,zrow532,mn,jn,jt,jo,ln,lm,gm,failure,cut,b.p8,b.p10,b.p11,b.p15,b.un,b.sn,b.ht,b.ha,band.xx,band.cap,cc73,extra73_0a0]
     ·linarith only[layer,extra73_0a1]
     ·linarith only[crs3,u0,fee,zrow35,zrow532,mn,jn,jt,jo,ln,lm,gm,failure,cut,b.p8,b.p10,b.p11,b.p15,b.un,b.sn,b.ht,b.ha,band.xx,band.cap,cc73,extra73_0a2c0]
     ·linarith only[crs3,u0,ri,fee,zrow76,mn,new0,jn,ln,gm,failure,cut,layer,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,b.sn,b.ht,b.ha,band.xx,cc73,extra73_0a3]
    ·left;linarith only[b.tn,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.op1,b.dn,b.ht,b.ixn,b.r0,u0,mn,band.cap,band.cc,band.xx,p2,new1,jn,ln,gm,failure,fee,cut,layer]
    ·rcases band.earlyLine32 rfl with mass70|mass70|mass70
     ·left;have cc73:=band.cutAll73 (by decide)
      norm_num at cc73
      have paySB73P32x1018n0:=prices ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩ ⟨by decide,by decide,by decide,SB73P32x1018n0⟩
      norm_num[Line53.total,Line53.offset] at paySB73P32x1018n0
      linarith only[u0,fee,mn,jn,jo,ln,lm,gm,failure,cut,layer,mass70,b.n3,b.p8,b.p11,b.p15,b.un,b.sn,b.ha,b.hb,b.hm,band.xx,cc73,paySB73P32x1018n0]
     ·right;right;left;linarith only[b.n1,b.n3,b.p10,b.p15,b.tn,b.sn,b.ha,b.ixn,b.r4,gate.short41b,band.cc,band.xx,u0,fee,mn,new1,jn,lm,gn,gm,failure,cut,layer,mass70]
     ·have p71P32y60x455q0:=prices ⟨1933399889,1800386943,-1691291443,448730729,948587164,-1397301894,-460499907,0,153713378,1699873056,25421791,37457009,-378947661,100,2360968,36022828,43573551⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseP32y60x455q0⟩
      norm_num[Line53.total,Line53.offset] at p71P32y60x455q0
      left;linarith only[b.n0,b.n1,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r4,fit65.variation,band.cc,band.xx,u0,fee,mn,p2,new1,jn,lm,gn,gm,failure,cut,mass70,p71P32y60x455q0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,fit65.range,b.p10,b.p14,b.p15,b.p16,b.bn,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,band.cap,band.cc,band.xx,fee,new1,jn,ln,lm,gn,failure,zrow307,zrow532]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,fit65.range,b.p8,b.p9,b.p15,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,band.cap,band.cc,band.xx,fee,mn,jn,ln,lm,gn,failure,cut,zrow307,zrow308,zrow532]
