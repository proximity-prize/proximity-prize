import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteA128x0x60 {P:ℤ} (hp:128≤P):Rules53 .a P ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.he.1
  have J:=h.oddLimit
  have K:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,K,h.q.hr,I,h.so,A,un,D,h.cz,ezr,erz,kz,l,y]
  ·linarith only[lev,K,B,h.q.hr,I,h.so,A,un,D,ezr,kz,t,l,qz,y]
  ·linarith only[lev,K,B,h.q.hr,I,A,un,yn,D,h.cz,F,ezr,erz,t,y,J]
  ·linarith only[lev,K,B,A,un,uv,yn,D,F,ezr,erz,kz,t,qz,y,J]
  ·linarith only[lev,K,B,I,A,uv,yn,D,h.cz,F,ezr,erz,kz,t,y,J]
  ·linarith only[lev,K,B,h.so,A,ut,uv,D,h.cz,F,ez,kz,kwz,t,y]
  ·linarith only[lev,K,B,A,un,D,F,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,K,B,A,un,uv,D,h.cz,F,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hL
  have D:=h.q.hv.2
  have F:=h.oddLimit
  have I:=h.q.hc
  have J:=h.q.hi
  have K:=h.bi
  have M:=h.so
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,K,D,h.q.hK,h.q.he.2,M,A,un,uv,I,cm,N,B,her,y,s0]
   ·linarith only[lev,J,K,h.q.ha,h.q.he.2,M,A,un,uv,ue,I,cm,N,B,her,y,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,K,D,M,A,un,uv,yn,I,cm,N,B,her,t,y,F,s0]
   ·linarith only[lev,J,K,D,h.q.ha,M,A,uv,ue,I,cm,N,B,her,t,y,s0]
  ·linarith only[lev,J,K,M,A,un,uv,yn,cm,N,B,gr,her,t,l,y,F]
  ·linarith only[lev,J,K,D,M,A,uv,ue,yn,cm,N,B,gr,her,t,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,N,B,I,A,un,uv,K,J,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,N,B,I,A,un,uv,K,J,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,N,B,re,I,A,uv,K,cm,J,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0]
   ·linarith only[lev,h.q.hi,F,B,I,A,ut,uv,ue,cm,J,hk,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,D,N,B,I,A,uv,K,cm,J,hs,rv,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,g,y,s1,s11,s2]
     ·linarith only[lev,F,D,B,I,A,uv,ue,J,hk,rv,hL,g,y,s1,s11,s21]
     ·linarith only[lev,h.q.hi,F,B,I,A,ut,uv,ue,J,hk,rv,y,s1,s11,s2,s21]
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,hL,y,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.ha
  have M:=h.b0
  have N:=h.so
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
   ·linarith only[lev,M,B,K,D,A,uv,ue,F,J,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,M,B,K,D,A,uv,av,F,J,I,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,M,B,K,D,A,uv,av,F,J,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,M,B,K,D,re,A,uv,F,J,I,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,B,D,re,N,A,uv,F,cm,J,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,M,B,D,A,ut,uv,av,F,J,I,hg,high.eq,high.w2,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,h.bi,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,h.bi,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,h.bi,B,K,D,A,uv,F,cm,J,I,high.eq,high.w2,lm,la,y7,eq7]
    ·linarith only[lev,B,D,N,A,uv,ue,F,cm,J,I,high.eq,high.w2,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,M,B,h.q.hK,N,A,uv,ue,J,I,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,M,B,D,N,A,uv,ue,J,I,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,M,B,D,N,A,uv,ue,F,cm,J,I,high.eq,high.w2,la,cg,y]
theorem siteA128x1x60 {P:ℤ} (hp:128≤P):Rules53 .a P ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,D,J,K,A,yn,F,M,ezr,erz,kz,kwz,l,y,B]
  ·linarith only[lev,D,J,K,A,ue,yn,F,cm,ezr,erz,kz,l,qz,y,B]
  ·linarith only[lev,D,J,h.q.he.1,A,uv,ur,yn,F,M,I,ezr,erz,t,y,B]
  ·linarith only[lev,D,J,K,A,ue,yn,F,I,ezr,erz,kz,t,qz,y,B]
  ·linarith only[lev,D,J,h.q.he.1,K,A,uv,ur,yn,F,M,I,erz,t,y,B]
  ·linarith only[lev,D,J,K,A,ut,uv,F,M,I,ez,kz,kwz,t,y,B]
  ·linarith only[lev,D,J,h.q.he.2,A,ue,F,I,ez,erz,kz,t,qz,y,B]
  ·linarith only[lev,D,J,h.q.he.2,K,A,F,M,I,ez,ezr,erz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.bi
  have K:=h.cz
  have M:=h.q.hv.2
  have N:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,D,J,h.q.hK,I,N,A,un,uv,h.q.hc,cm,K,F,her,y,B,s0]
   ·linarith only[lev,D,J,h.q.ha,N,A,un,uv,ya,cm,K,F,ef,her,t,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,J,I,N,A,un,uv,h.q.hc,cm,K,F,her,t,y,B,s0]
   ·linarith only[lev,D,J,M,h.q.ha,N,A,uv,ya,cm,K,F,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,J,I,N,A,un,uv,cm,K,F,her,t,l,y,B,s0]
   ·linarith only[lev,D,J,M,h.q.ha,N,A,uv,ya,cm,K,ef,her,t,l,y,B,s0]
  ·linarith only[lev,D,J,M,I,A,uv,cm,K,F,hw,ef,gr,her,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,I,D,J,A,uv,ue,N,K,hg,hk,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,I,D,J,A,un,uv,N,K,hg,hk,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,cm,K,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,I,D,J,A,un,uv,N,K,hg,hk,rv,lmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,I,re,J,A,ue,cm,K,hk,rv,hL,l,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hk,rv,l,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hs,rv,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,I,D,J,A,un,uv,cm,K,hk,rv,lmu,g,y,B,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hk,rv,g,y,B,s0,s1,s2]
     ·linarith only[lev,F,I,D,J,A,uv,ue,K,hk,rv,hL,g,y,B,s0,s1,s21]
     ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·linarith only[lev,F,I,D,J,A,un,ue,K,hk,y,B,s0,s1,s11,s2,s21,s3]
      ·have s36:1≤e:=by have:=F;omega
       have s37:=hv s3
       linarith only[lev,F,I,D,J,A,ue,ya,K,hk,rv,y,B,s1,s11,s2,s21,s31,s37]
     ·linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hk,rv,hL,y,B,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.oddLimit
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hc
  have M:=h.b0
  have N:=h.so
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
   ·linarith only[lev,D,M,B,N,A,uv,ya,K,J,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,M,B,N,A,ut,uv,ya,K,J,I,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,M,B,N,A,uv,ya,K,J,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,M,B,N,A,uv,ya,K,J,I,hg,high.eq,high.w2,lm,la,y,F]
   ·linarith only[lev,D,M,B,N,A,uv,ya,K,cm,J,high.eq,high.w2,lm,la,y,l,F]
   ·linarith only[lev,D,M,h.q.hv.1,B,N,A,ut,ya,K,J,I,hg,high.eq,lm,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,h.bi,h.q.ha,B,A,av,ya,cm,J,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,h.bi,B,A,ut,ya,cm,J,high.w2,high.w5,lm,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,h.bi,B,A,uv,av,ya,cm,J,I,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,M,h.q.ha,B,A,uv,ya,K,cm,J,I,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,D,M,B,N,A,uv,ue,J,I,high.eq,high.w2,lm,la,g,cg,y,F]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,D,M,B,N,A,uv,ue,J,I,high.eq,high.w2,lm,la,g,cg,y,F]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,M,B,N,A,uv,ue,cm,J,I,high.eq,high.w2,lm,la,cg,y,F]
theorem siteA128x2x60 {P:ℤ} (hp:128≤P):Rules53 .a P ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,B,J,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,B,J,A,un,D,ez,ezr,erz,kz,kwz,t,l,x,qz,y]
  ·linarith only[lev,B,J,A,un,ue,yn,D,K,F,I,ezr,erz,kwz,t,y,h.oddLimit]
  ·linarith only[lev,B,J,A,un,D,F,I,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,B,J,A,un,D,K,F,I,ez,ezr,erz,kz,kwz,t,y]
  ·linarith only[lev,B,J,h.so,A,ut,uv,D,K,F,ez,kz,kwz,t,x,y]
  ·linarith only[lev,B,J,h.so,A,D,F,I,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,B,h.q.he.2,h.so,A,uv,D,K,F,I,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.so
  have K:=h.cz
  have M:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,D,h.bi,h.q.hK,B,J,A,un,uv,h.q.hc,cm,K,F,I,her,y,s0]
   ·linarith only[lev,D,M,h.q.ha,B,J,A,un,uv,ue,h.q.hc,cm,K,F,I,her,y,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,M,B,J,A,un,uv,ue,cm,K,F,I,her,t,y,s0]
   ·linarith only[lev,D,M,h.q.hv.2,h.q.ha,B,J,A,uv,ue,cm,K,F,I,her,t,y,s0]
  ·linarith only[lev,D,M,B,J,A,un,uv,ue,cm,K,F,I,gr,her,t,y]
  ·linarith only[lev,D,M,h.q.hv.2,B,J,A,uv,ue,cm,K,F,I,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hi
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,Q,B,J,A,uv,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,D,B,J,A,un,uv,N,K,hg,hk,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,Q,B,J,A,uv,N,K,hg,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,F,I,D,B,J,A,uv,N,K,hg,hk,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,Q,B,J,A,uv,N,cm,K,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,I,D,B,J,A,uv,N,K,hg,hk,rv,lmu,xmu,t,y,s0]
   ·linarith only[lev,F,I,B,J,A,ut,uv,ue,cm,K,hk,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,D,Q,B,J,A,uv,N,cm,K,hs,rv,hL,hX,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,I,D,B,J,A,un,uv,cm,K,hk,rv,lmu,xmu,g,y,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,I,B,J,A,uv,ue,cm,K,hk,rv,xmu,g,y,s0,s1,s2]
     ·linarith only[lev,F,I,B,J,A,uv,ue,K,hk,rv,hL,hX,g,y,s0,s1,s21]
     ·linarith only[lev,F,I,B,J,A,ut,uv,ue,K,hk,rv,xmu,y,s1,s11,s2,s21]
     ·linarith only[lev,F,I,B,J,A,uv,ue,cm,K,hk,rv,hL,hX,y,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.b0
  have M:=h.q.hc
  have N:=h.so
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
   ·linarith only[lev,K,D,B,A,uv,ue,M,J,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,K,D,h.q.ha,B,A,uv,M,J,I,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,K,D,h.q.ha,B,A,uv,av,M,J,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,K,D,h.q.ha,B,A,uv,M,J,I,F,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,K,D,B,re,N,A,uv,cm,J,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,K,D,B,A,ut,uv,av,M,J,I,hg,high.eq,high.w2,la,y,t,x]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,h.bi,B,A,ut,av,cm,J,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,h.q.hi,h.bi,B,A,ut,cm,J,F,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,D,B,N,A,uv,cm,J,I,F,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,D,B,N,A,uv,ue,cm,J,I,F,high.eq,high.w2,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,K,D,B,N,A,uv,ue,J,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,K,D,B,N,A,uv,ue,J,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,K,D,B,N,A,uv,ue,M,J,I,F,high.eq,hw,high.w2,la,cg,y]
