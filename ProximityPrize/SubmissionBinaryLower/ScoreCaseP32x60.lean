import ProximityPrize.SubmissionBinaryLower.Fits65
import ProximityPrize.SubmissionBinaryLower.StableGuard63
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteP32x0x60:Rules53 .p 32 ⟨208886676,109817879,-415363707,100737469,106944434,-97864184,-64681041,0,6327776,44851929,0,5000000000,-52198629,13765039,3525289,1745602,5476782⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.q.hr
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.q.hX
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·linarith only[lev,J,F,K,A,un,B,N,ezr,erz,t,l,x,y,s1]
    ·linarith only[lev,J,D,F,K,A,B,N,ez,ezr,erz,t,l,x,y,s1]
   ·linarith only[lev,J,F,re,K,A,B,N,ez,ezr,erz,kz,l,x,y,s0]
  ·linarith only[lev,J,D,F,K,A,cm,N,ez,ezr,erz,kz,l,x,qz,y]
  ·linarith only[lev,J,D,F,h.q.he.1,K,A,ut,B,N,I,M,ezr,erz,t,y]
  ·linarith only[lev,J,D,F,re,K,A,B,cm,I,M,ezr,erz,kz,qz,y]
  ·linarith only[lev,J,D,F,h.q.he.1,K,A,B,N,I,M,ezr,erz,kz,t,y]
  ·linarith only[lev,J,re,K,A,B,N,I,ez,ezr,erz,kz,kwz,t,x,y]
  ·linarith only[lev,J,D,F,re,K,A,B,cm,I,M,ezr,erz,kz,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·linarith only[lev,J,h.q.he.2,K,A,ut,B,N,I,M,ez,kz,kwz,t,y,s0]
   ·linarith only[lev,h.q.hi,J,K,A,ut,uv,B,N,I,M,ez,kz,t,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.oddLimit
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.hi
  have M:=h.bi
  have N:=h.cz
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,M,B,h.q.hK,Q,A,un,uv,yn,I,cm,N,J,F,her,y,D,s0]
   ·linarith only[lev,M,B,h.q.ha,Q,A,un,uv,ue,yn,cm,N,J,F,her,t,y,D,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,K,M,B,Q,A,uv,yn,I,cm,N,J,F,her,j,y,D,s0]
   ·linarith only[lev,K,M,B,h.q.ha,Q,A,uv,yn,I,cm,N,J,F,her,j,y,D,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,K,M,B,Q,A,uv,yn,I,cm,N,F,her,t,l,y,D,s0]
   ·linarith only[lev,K,M,B,h.q.he.2,Q,A,un,av,I,N,F,hg,her,t,l,y,s0]
  ·linarith only[lev,K,M,B,A,uv,cm,N,J,F,ie,hw,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,I,B,N,D,J,A,uv,ue,F,K,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,B,D,J,A,un,uv,F,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,B,N,D,re,J,A,uv,F,K,hg,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,I,B,D,re,J,A,uv,F,K,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,B,N,D,re,J,A,uv,cm,K,hs,rv,lmu,l,x,y,g,s0]
    ·linarith only[lev,I,B,D,re,J,A,uv,F,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,B,re,J,A,ut,cm,K,ie,hk,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,I,D,J,A,ut,cm,K,hs,rv,l,x,y,g,s03,s07,s1]
     ·linarith only[lev,I,B,D,J,A,un,uv,cm,K,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,B,N,D,J,A,uv,F,K,h.q.hL,h.q.hX,hg,hs,rv,y,h.limit,s0]
   ·linarith only[lev,I,B,D,re,J,A,uv,F,K,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.q.hi
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.bi
  have R:=h.b0
  have S:=h.vCases
  have U:=h.q.hp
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
   ·linarith only[lev,R,B,D,M,A,uv,N,I,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,R,B,D,M,A,uv,N,I,F,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,R,B,M,A,uv,N,I,J,hg,ie,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,K,R,B,M,A,uv,N,I,F,J,hg,ie,high.eq,high.w2,la,y,t]
   ·linarith only[lev,R,B,M,A,un,uv,N,I,hg,ie,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 U (by decide) (11) with s0|s0
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (10) with s2|s2
      ·linarith only[lev,R,B,h.q.ha,D,M,A,ut,N,I,F,hg,high.eq,la,y,t,x,s2]
      ·linarith only[lev,Q,M,A,ut,N,I,F,hg,ie,high.eq,high.w2,la,y,t,x,s1,s2]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,R,B,D,A,uv,N,I,F,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·linarith only[lev,K,Q,B,M,A,uv,cm,I,F,ie,high.eq,la,g,y,t,x,s0]
   ·linarith only[lev,Q,B,D,M,A,ut,cm,I,J,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,Q,B,D,A,ut,cm,I,F,J,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=K;omega
      linarith only[lev,Q,B,D,A,ut,cm,I,F,J,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,Q,B,D,M,A,uv,cm,I,F,J,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,K,R,B,D,M,A,uv,I,F,J,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,K,R,B,D,M,A,uv,I,J,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,Q,B,D,A,ut,I,F,J,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=K;omega
     linarith only[lev,K,Q,D,A,ut,I,F,J,high.eq,high.w2,la,g,cg,y,s0,s11,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,K,R,B,D,M,A,uv,I,F,J,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 U (by decide) (31) with s2|s2
     ·linarith only[lev,B,D,A,ut,av,I,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03,s2]
     ·linarith only[lev,Q,B,M,A,ut,cm,I,ie,high.eq,lm,la,y,s0,s02,s03,s1,s2]
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 U (by decide) (32) with s2|s2
     ·linarith only[lev,Q,D,A,ut,cm,I,high.eq,high.w2,la,y,s0,s02,s03,s1,s11,s13,s2]
     ·linarith only[lev,K,Q,M,A,un,uv,cm,I,ie,high.eq,high.w2,la,g,y,s02,s03,s2]
   ·linarith only[lev,Q,B,D,M,A,ut,cm,I,F,J,high.eq,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,Q,B,D,M,A,uv,N,I,F,J,hg,high.eq,high.w2,lm,la,cg,y]
theorem siteP32x1x60:Rules53 .p 32 ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.he.2
  have N:=h.so
  have Q:=h.cz
  have R:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,I,K,h.q.hs,N,A,ue,yn,D,Q,erz,kwz,l,x,y,B]
  ·linarith only[lev,I,K,h.q.hs,N,A,ue,yn,D,cm,erz,kwz,l,x,qz,y,B]
  ·linarith only[lev,I,K,h.q.hv.1,R,A,ur,yn,D,Q,F,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hr,R,N,A,ur,yn,D,F,J,erz,az,ar,t,qz,y,B]
  ·linarith only[lev,K,h.q.hr,R,N,A,ur,yn,D,Q,F,J,erz,az,ar,t,y,B]
  ·linarith only[lev,I,K,M,N,A,ue,D,Q,F,ez,erz,kwz,t,x,y,B]
  ·linarith only[lev,I,K,M,N,A,ue,D,F,J,ez,erz,kwz,t,qz,y,B]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·linarith only[lev,K,h.q.hK,M,N,A,uk,D,Q,F,J,ez,kwz,t,y,B,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·linarith only[lev,I,K,N,A,D,Q,F,J,ezr,erz,t,y,B,s0,s1,s2]
     ·rcases step53 w (0) with s3|s3
      ·linarith only[lev,I,K,M,N,A,ut,D,Q,F,J,t,y,B,s0,s1,s3]
      ·linarith only[lev,I,K,M,N,A,ut,D,Q,F,J,t,y,B,s0,s1,s3]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,I,K,N,A,uv,ya,D,Q,F,J,erz,kz,t,y,B,s0,s11]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hv.2
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,K,R,A,un,uv,I,cm,Q,J,F,her,t,y,B,s0]
   ·linarith only[lev,D,N,h.q.ha,R,A,un,uv,ya,cm,Q,J,F,ef,her,t,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,M,K,R,A,uv,I,Q,J,F,hg,her,j,y,B,s0]
   ·linarith only[lev,D,N,M,h.q.ha,R,A,uv,ya,cm,Q,J,F,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,M,K,R,A,uv,I,Q,F,hg,ef,her,l,y,B,s0]
   ·linarith only[lev,D,N,M,h.q.ha,R,A,uv,ya,I,cm,Q,F,her,t,l,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,K,R,A,un,uv,I,Q,J,F,hg,ef,her,y,B,s0]
   ·linarith only[lev,D,N,A,un,uv,ya,I,cm,Q,J,F,ie,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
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
    ·linarith only[lev,F,I,h.q.ha,D,h.q.hs,J,A,un,ue,ya,N,K,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,I,D,J,A,un,uv,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,h.q.ha,re,J,A,ue,ya,N,K,hg,hs,rv,lmu,xmu,l,y,B,s0]
    ·linarith only[lev,F,I,D,re,J,A,ue,N,K,hg,hs,rv,xmu,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,re,J,A,ue,ya,cm,K,hs,rv,lmu,xmu,x,y,g,B,s0]
    ·linarith only[lev,F,I,D,re,J,A,ue,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·linarith only[lev,I,D,re,J,A,un,ue,cm,K,hs,l,x,y,g,B,s0,s2]
      ·linarith only[lev,I,D,re,J,A,un,ue,cm,K,hs,rv,hL,l,x,y,g,B,s2]
     ·linarith only[lev,I,D,re,J,A,un,ue,cm,K,hs,rv,hL,l,x,y,g,B,s1]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,un,ue,cm,K,hs,rv,l,x,y,g,B,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,h.q.hK,h.q.ha,D,J,A,un,ue,ya,N,K,h.q.hL,hg,hs,hX,y,B,s0]
   ·linarith only[lev,F,I,D,J,A,un,ue,N,K,hs,rv,hX,lmu,xmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.so
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.vCases
  have R:=h.q.hv.1
  have S:=h.oddLimit
  have U:=h.b0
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
   ·linarith only[lev,B,D,K,A,ue,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x,S]
   ·linarith only[lev,B,D,K,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t,x,S]
   ·linarith only[lev,B,U,D,h.q.hs,K,A,ut,ya,M,I,J,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,B,U,D,h.q.hs,K,A,ut,ya,M,I,F,J,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,B,U,R,D,K,A,ut,ya,M,I,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·linarith only[lev,B,U,R,D,K,A,ut,ya,M,I,F,hg,high.eq,la,y,t,x,s2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only[lev,B,U,R,K,A,ut,ya,M,I,F,hg,high.eq,la,y,t,x,s0,s3]
       ·linarith only[lev,B,N,R,D,K,A,ut,ya,M,I,F,hg,high.eq,y,t,x,s2,s3]
     ·have s16:1≤e:=by have:=B;omega
      linarith only[lev,B,U,K,A,ut,ya,M,I,F,hg,high.eq,lm,la,y,t,x,s11,s13]
    ·linarith only[lev,B,N,D,K,A,uv,ya,M,I,F,high.eq,high.w2,lm,la,y,t,x,s0]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,B,N,A,ut,ya,cm,I,J,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,cm,I,J,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,B,N,A,ut,ya,cm,I,F,J,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=B;omega
      linarith only[lev,B,N,D,A,ut,ya,cm,I,F,J,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,B,N,D,K,A,un,uv,ya,cm,I,F,J,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,B,N,D,K,A,uv,ya,I,F,J,high.w2,high.w5,lm,la,g,cg,y,s0]
   ·linarith only[lev,B,N,D,K,A,ut,ya,I,J,high.w2,high.w5,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,B,N,K,A,ut,ya,I,F,J,high.w2,high.w5,lm,la,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,I,F,J,high.eq,high.w2,lm,la,cg,y,s0,s11,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,B,N,D,K,A,uv,ya,I,F,J,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,B,N,D,K,A,ut,ya,cm,I,high.eq,lm,la,g,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,I,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s11,s13]
   ·linarith only[lev,B,N,D,K,A,ut,ya,cm,I,F,J,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,B,N,D,K,A,uv,ya,cm,I,F,J,high.w2,high.w5,lm,la,cg,y,S]
theorem siteP32x2x60:Rules53 .p 32 ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.he.2
  have K:=h.bi
  have M:=h.cz
  have N:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,B,K,A,un,ue,D,M,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,B,K,A,D,cm,ez,ezr,erz,kz,kwz,t,l,x,qz,y]
  ·linarith only[lev,B,K,A,un,ue,yn,D,M,F,I,ezr,erz,kwz,t,y,h.oddLimit]
  ·linarith only[lev,B,K,A,cm,M,F,I,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,B,K,A,un,D,M,F,I,ez,ezr,erz,kz,kwz,t,y]
  ·linarith only[lev,B,K,J,A,uv,D,M,F,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,B,K,N,A,ue,D,F,I,ez,ezr,erz,kwz,t,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·linarith only[lev,K,J,N,A,ut,D,M,F,I,ez,kz,kwz,t,y,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·linarith only[lev,B,K,J,N,A,uv,D,M,F,I,ez,kz,y,s0,s2]
     ·rcases step53 w (0) with s3|s3
      ·linarith only[lev,B,h.b0,J,N,A,ut,D,M,F,I,y,s0,s1,s2,s3]
      ·linarith only[lev,B,h.b0,J,N,A,ut,D,M,F,I,kz,y,s0,s1,s3]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,B,K,N,A,uv,D,M,F,I,ez,kz,t,y,s0,s16]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.so
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,D,h.bi,h.q.hK,B,M,A,un,uv,ue,cm,K,J,F,her,y,s0]
   ·linarith only[lev,D,N,h.q.ha,B,M,A,un,uv,ue,cm,K,J,F,ef,her,y,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,I,B,M,A,uv,ue,cm,K,J,F,ef,her,y,s0]
   ·linarith only[lev,D,N,I,h.q.ha,B,M,A,uv,cm,K,J,F,ef,her,j,y,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,I,B,re,M,A,uv,cm,K,J,F,ef,her,y,s0]
   ·linarith only[lev,D,N,I,B,M,A,un,av,h.q.hc,K,F,hg,her,t,l,y,s0]
  ·linarith only[lev,D,h.bi,I,B,A,uv,cm,K,J,F,hw,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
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
   ·rcases nu with s0|s0
    ·linarith only[lev,D,K,F,Q,B,I,A,uv,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,K,F,B,I,A,un,uv,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,K,F,Q,B,I,A,uv,N,J,hg,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,D,K,F,B,I,A,uv,N,J,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,K,Q,B,I,A,uv,ue,cm,J,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,D,K,F,B,I,A,uv,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·linarith only[lev,h.bi,B,re,I,A,un,ue,cm,J,hk,l,x,y,g,s0,s2]
      ·linarith only[lev,K,B,re,I,A,ut,cm,J,hs,l,x,y,g,s0,s1,s2]
     ·rcases step53 w (1) with s2|s2
      ·linarith only[lev,K,B,re,I,A,ut,cm,J,hs,l,x,y,g,s0,s1,s2]
      ·linarith only[lev,K,B,re,I,A,ut,ue,cm,J,hs,l,x,y,g,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,D,K,B,I,A,ut,cm,J,hs,rv,l,x,y,g,s07,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·linarith only[lev,D,h.bi,F,B,I,A,uv,cm,J,hk,l,x,y,g,s1,s3]
       ·linarith only[lev,h.bi,F,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s1,s3]
      ·linarith only[lev,D,K,F,B,I,A,uv,ya,cm,J,hs,l,x,y,g,s01,s1,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,K,Q,B,I,A,un,uv,N,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,K,B,I,A,un,uv,cm,J,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.hi
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
  have R:=h.q.hc
  have S:=h.q.hp
  have U:=h.vCases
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
   ·linarith only[lev,N,D,B,M,A,uv,R,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,N,D,B,M,A,uv,R,J,F,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,N,D,B,M,A,uv,R,J,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,K,N,D,B,M,A,uv,R,J,F,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,N,D,B,M,A,un,uv,R,J,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 S (by decide) (11) with s0|s0
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 S (by decide) (10) with s2|s2
      ·linarith only[lev,N,h.q.hv.1,D,h.q.ha,B,M,A,ut,R,J,F,hg,high.eq,y,t,x,s2]
      ·linarith only[lev,N,B,M,A,ut,cm,J,F,high.eq,high.w2,la,g,y,t,x,s1,s2]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,N,D,B,A,uv,R,J,F,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·linarith only[lev,K,N,D,B,M,A,uv,cm,J,F,high.eq,la,g,y,t,x,s0]
   ·linarith only[lev,K,Q,B,M,A,ut,uv,cm,J,I,high.w2,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,Q,B,A,ut,av,cm,J,F,I,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,A,ut,cm,J,F,I,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,K,Q,B,M,A,un,uv,cm,J,F,I,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,K,N,D,B,M,A,uv,J,F,I,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases splitGap53 S (by decide) (22) with s1|s1
    ·linarith only[lev,N,D,B,M,A,ut,uv,J,I,high.eq,la,g,cg,y,s0,s02,s1]
    ·linarith only[lev,N,D,B,M,A,un,uv,J,I,high.eq,high.w2,la,cg,y,s0,s02,s1]
   ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 S (by decide) (20) with s2|s2
     ·linarith only[lev,Q,D,h.q.ha,B,A,ut,J,F,I,high.w2,high.w5,lm,la,cg,y,s0,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,K,Q,M,A,ut,J,F,I,high.w2,high.w5,g,cg,y,s0,s1,s4]
       ·rcases step53 i 0 with s5|s5
        ·rcases step53 a (0) with s6|s6
         ·linarith only[lev,K,Q,B,A,ut,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s6]
         ·linarith only[lev,Q,B,A,ut,J,F,I,high.eq,high.w5,lm,g,cg,y,s0,s1,s5,s6]
        ·linarith only[lev,Q,B,A,ut,ay,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s3,s5]
      ·linarith only[lev,Q,D,B,A,ut,ya,J,F,I,high.eq,high.w5,lm,g,cg,y,s0,s1,s3]
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 S (by decide) (21) with s2|s2
     ·linarith only[lev,K,Q,B,A,ut,J,F,I,high.w2,g,cg,y,s0,s1,s13,s2]
     ·linarith only[lev,K,Q,B,A,ut,uv,J,F,I,high.eq,high.w2,g,cg,y,s0,s11,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,K,N,D,B,M,A,uv,J,F,I,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,K,N,D,B,M,A,uv,cm,J,high.eq,high.w2,la,g,y,s0,s02,s03]
   ·linarith only[lev,K,N,B,M,A,ut,uv,cm,J,F,I,high.eq,high.w2,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,D,B,re,M,A,uv,J,F,I,high.eq,hw,high.w2,la,g,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 44000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseP32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨208886676,109817879,-415363707,100737469,106944434,-97864184,-64681041,0,6327776,44851929,0,5000000000,-52198629,13765039,3525289,1745602,5476782⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  have c0:=prices ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨313513874,156757107,-245700146,59354617,63496056,-28343495,-34990237,0,3129308,50,0,150000500,-34793326,0,2985078,853988,3381850⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_1_63⟩
  norm_num[Line53.total,Line53.offset] at c1
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.hz,b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,p2,fee,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p8,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p0,p1]
    · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,p2,fee,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p8,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p0,p1]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cc,band.xx,p1,p2,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,cut,p0]
    · linarith only[b.hz,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,p0,p2,fee,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.n3,b.p8,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p1]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,p0,p1,p2,fee,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n1,b.n3,b.p8,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,p1,p2,fee,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n3,b.p8,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p0]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,p1,p2,fee,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n1,b.p8,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p0]
    · linarith only[b.hz,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,p0,p2,fee,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.n3,b.p8,b.p12,b.p13,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p1]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,band.xx,p1,p2,fee,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n3,b.p8,b.p10,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,band.zn,ri,le,cut,p0]
    · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,band.xx,p2,fee,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p8,b.p10,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,band.zn,ri,le,cut,p0,p1]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,band.cap,band.cc,band.xx,p2,fee,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p16,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,mn,ri,le,cut,p0,p1]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,mn,band.cap,band.cc,band.xx,fee,cut,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p12,b.p13,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p0,p1,p2]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p2,fee,cut,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p0,p1]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cc,band.xx,p1,p2,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,p0]
    · linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p0,fee,cut,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.n3,b.p12,b.p13,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p1,p2]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n1,b.n3,b.p12,b.p13,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p2]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p1,p2,fee,cut,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p0]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p1,fee,cut,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n1,b.p12,b.p13,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p0,p2]
    · linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p0,fee,cut,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.n3,b.p12,b.p13,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p1,p2]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,b.op1,mn,band.cap,band.cc,band.xx,p1,p2,fee,cut,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.hz,b.n3,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p0]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,b.op1,mn,band.cap,band.cc,band.xx,p2,fee,cut,c0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p0,p1]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p2,fee,cut,c1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,p0,p1]