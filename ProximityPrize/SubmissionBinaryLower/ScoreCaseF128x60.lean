import ProximityPrize.SubmissionBinaryLower.JoinRanges70
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.BranchF128Cert0x66
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.Strong53

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteF128x0x60 {P:ℤ} (hp:128≤P):Rules53 .f P ⟨222552560,109817879,-415363707,93639859,114042044,-96854764,-36799570,0,35389610,27503659,0,5000000000,-80476446,20,5283145,0,1996190⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.bi,h.q.hr,h.q.he.1,h.so,A,un,h.q.hc,h.cz,ezr,erz,kz,l,y]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.bi,h.q.hv.2,h.so,A,ut,uv,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
   ·linarith only[lev,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B]
   ·linarith only[lev,h.q.hi,I,J,A,un,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
   ·linarith only[lev,h.q.hi,I,F,J,A,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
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
    ·linarith only[lev,F,D,N,B,re,I,A,uv,K,J,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,N,B,re,I,A,uv,K,J,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0]
   ·linarith only[lev,h.q.hi,F,B,I,A,ut,uv,ue,cm,J,hk,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,D,N,B,I,A,uv,ue,K,J,hs,rv,hL,lmu,g,y,s0]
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
  have K:=h.bi
  have M:=h.so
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
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,l,h.limit]
   ·linarith only[lev,h.q.hi,h.b0,B,h.q.ha,D,A,uv,F,J,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,l,h.limit]
   ·linarith only[lev,h.q.hi,h.b0,B,h.q.ha,D,A,uv,av,F,J,I,hg,high.eq,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,B,D,M,A,uv,cm,J,I,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,B,D,M,A,uv,cm,J,I,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,K,B,D,M,A,uv,F,J,I,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,cg,y]
theorem siteF128x1x60 {P:ℤ} (hp:128≤P):Rules53 .f P ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.bi,A,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y,B]
  ·linarith only[lev,h.q.hi,h.bi,A,un,ue,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,kwz,t,y,B]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.q.he.2,h.so,A,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,kwz,low,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,D,I,h.q.ha,M,A,un,uv,ue,ya,cm,J,F,ef,her,y,x,B]
   ·linarith only[lev,D,I,h.q.he.2,M,A,un,uv,ue,cm,J,F,gr,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[lev,D,I,M,A,un,uv,ue,cm,J,F,ef,her,a1,y,B,s0]
    ·linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,F,ef,her,a1,y,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,D,I,M,A,un,uv,ue,cm,J,F,ef,her,a1,y,B,s0]
    ·linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,ef,her,a1,l,y,B,s0]
   ·linarith only[lev,D,I,K,h.q.he.2,A,uv,cm,J,F,hw,ef,gr,her,a1,y,B]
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
    ·linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,I,D,J,A,uv,ue,N,K,hg,hs,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,I,D,J,A,un,uv,N,K,hg,hs,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,I,h.q.hv.2,D,J,A,ut,N,K,hg,hk,hs,lmu,t,y,B,s0,s1]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lev,F,I,D,J,A,uv,ya,N,K,hg,hs,rv,lmu,t,y,B,s0,s11]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,I,re,J,A,ue,cm,K,hs,rv,hL,l,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hs,rv,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,I,D,J,A,un,uv,cm,K,hs,rv,lmu,g,y,B,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hs,rv,g,y,B,s0,s1,s2]
     ·linarith only[lev,F,I,D,J,A,uv,ue,K,hs,rv,hL,g,y,B,s0,s1,s21]
     ·linarith only[lev,F,I,D,J,A,uv,ue,K,hs,rv,hL,y,B,s0,s1,s2,s21]
     ·linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hs,rv,hL,y,B,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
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
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,hg,high.w2,lm,la,y,t,l,J]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,F,hg,high.w2,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,hg,high.w2,high.w5,lm,la,y,l]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,hg,high.w2,high.w5,lm,la,y,l]
   ·linarith only[lev,D,N,h.q.hv.1,B,K,A,ut,ya,M,I,F,hg,high.eq,lm,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,h.bi,h.q.ha,B,A,av,ya,cm,I,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,h.bi,B,A,ut,ya,cm,I,high.w2,high.w5,lm,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,h.bi,B,K,A,uv,ya,cm,I,F,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,h.bi,B,K,A,uv,ya,cm,I,F,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,D,B,K,A,uv,ue,ya,I,F,high.w2,high.w5,lm,la,g,cg,y,J]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,D,B,K,A,uv,ue,ya,I,F,high.w2,high.w5,lm,la,g,cg,y,J]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,B,K,A,uv,ue,ya,cm,I,F,high.w2,high.w5,lm,la,cg,y,J]
theorem siteF128x2x60 {P:ℤ} (hp:128≤P):Rules53 .f P ⟨220248125,177328338,-412225163,91945610,114167921,-206112891,-36814070,0,33897631,0,0,5000002400,-78498751,320,5232379,0,1972661⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.bi,A,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
  ·linarith only[lev,h.q.hi,h.bi,A,un,ue,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,kwz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.so,A,ut,uv,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,F,I,h.q.ha,B,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
   ·linarith only[lev,I,h.q.hv.2,B,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,F,I,B,J,A,un,uv,ue,cm,K,D,gr,her,t,y]
   ·linarith only[lev,F,I,B,J,A,un,uv,ue,cm,K,D,gr,her,a1,y]
   ·linarith only[lev,F,I,h.q.hv.2,B,J,A,uv,ue,cm,K,D,gr,her,a1,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.b0
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,N,B,I,A,un,uv,K,J,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,D,F,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,N,B,I,A,un,uv,K,J,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,D,F,B,I,A,un,uv,K,J,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,N,B,I,A,un,uv,K,J,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,h.q.hv.2,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0]
   ·linarith only[lev,D,F,B,I,A,ut,uv,ue,cm,J,hk,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,F,N,B,I,A,un,uv,K,cm,J,hs,rv,hL,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,D,F,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,D,F,B,I,A,uv,ue,cm,J,hk,rv,g,y,s0,s1,s2]
     ·linarith only[lev,D,F,B,I,A,uv,ue,J,hk,rv,hL,g,y,s0,s1,s21]
     ·linarith only[lev,D,F,B,I,A,ut,uv,ue,J,hk,rv,y,s1,s11,s2,s21]
     ·linarith only[lev,D,F,B,I,A,uv,ue,cm,J,hk,rv,hL,y,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hc
  have K:=h.q.hi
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
   ·linarith only[lev,M,D,B,N,A,uv,J,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,M,D,B,N,A,uv,J,I,F,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,M,B,N,A,uv,ue,J,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,K,M,D,h.q.ha,B,A,uv,J,I,F,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,K,M,B,N,A,uv,ue,J,I,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,K,M,D,h.q.ha,B,A,uv,av,J,I,F,hg,high.eq,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,h.bi,h.q.ha,B,A,av,cm,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=K;omega
     linarith only[lev,K,h.bi,B,A,ut,cm,I,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,M,B,N,A,uv,cm,I,F,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,M,B,N,A,uv,cm,I,F,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,M,D,B,N,A,uv,ue,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,M,D,B,N,A,uv,ue,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,M,D,B,N,A,uv,ue,J,I,F,high.eq,hw,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 36000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseF128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have fine64:=band.fine hp
  have prF128fresh428:=prices ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certF128fresh428 hp⟩
  norm_num[Line53.total,Line53.offset] at prF128fresh428
  have mark0:=prices ⟨32703153,1351701,-29139949,6711650,7858924,-4773312,-2588584,0,2485638,50,0,5000000000,-5634475,20,372970,0,138088⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stF128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[b.n3,pp,band.mn]
  have p0:=prices ⟨222552560,109817879,-415363707,93639859,114042044,-96854764,-36799570,0,35389610,27503659,0,5000000000,-80476446,20,5283145,0,1996190⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨220248125,177328338,-412225163,91945610,114167921,-206112891,-36814070,0,33897631,0,0,5000002400,-78498751,320,5232379,0,1972661⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF128x2x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have fresh:=prices ⟨31351801,15676026,-24569925,5558361,6727201,-4140335,-2111486,0,2155547,50,0,5000000000,-4839612,20,311792,0,119750⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stF128highx65 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh
  have F128high0Price:=prices ⟨31351801,15676026,-24569925,5618007,6667555,-12284962,-2095471,0,2143674,16400447,0,5000000000,-4903215,20,332640,0,119090⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperF1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at F128high0Price
  have F128gapPrice:=prices ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF128gapx66 hp⟩
  norm_num[Line53.total,Line53.offset] at F128gapPrice
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cap,band.cc,fee,gate.short41b,fine64,mark0,p0]
    · rcases band.over128 level hp with small|tall
      · linarith only[b.n3,gate.short63,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,fee,pp,mn,p0,F128high0Price,small]
      · have qfine128:=band.fine (by omega)
        linarith only[b.n3,gate.short63,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prF128fresh428,mark0,pp,mn,p2,tall,qfine128]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,fee,gate.cross3,mark0,p1,F128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,fee,gate.short63,fine64,mark0,p0,fresh]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cap,band.cc,fee,gate.cross3,mark0,fresh,F128high0Price,F128gapPrice]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,band.cc,fee,gate.cross3,fine64,p2,fresh,F128gapPrice]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,fee,gate.cross3,mark0,p1,F128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,fee,gate.short41b,gate.short63,fine64,mark0,p0]
    · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,pp,mn,band.cc,fee,gate.cross3,fine64,mark0,p1,p2,fresh,F128gapPrice]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,fee,gate.short41b,fine64,mark0,p2]
    · rcases band.over128 level hp with more69|more69
      · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
        · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short63,fee,pp,F128high0Price,u70a,u70b,u70d]
        · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short63,fee,pp,F128high0Price,u70a,u70b,u70d]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,pp,mn,F128high0Price,u70a,u70b]
        · linarith only[b.n3,gate.short63,gate.cross15,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prF128fresh428,pp,mn,F128high0Price,u70b]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prF128fresh428,pp,mn,more69,u70a]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prF128fresh428,F128high0Price,u70a,u70c,band.mn]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,F128high0Price,u70a,u70b,u70c,band.mn]
      · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
        · linarith only[b.n3,u70a,more69]
        · linarith only[b.n3,u70a,more69]
        · linarith only[b.n3,u70a,more69]
        · linarith only[b.n3,gate.short63,gate.cross15,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prF128fresh428,pp,mn,F128high0Price,u70b]
        · have qfine128:=band.fine (by omega)
          linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prF128fresh428,pp,mn,u70a,qfine128]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prF128fresh428,F128high0Price,u70a,u70c,band.mn]
        · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,mn,F128high0Price,more69,u70a,u70c]
    · left
      linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,pp,mn,band.cc,fee,gate.cross3,fine64,mark0,p1,p2,fresh,F128gapPrice]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.short41b,fine64,mark0,p0]
    · rcases band.over128 level hp with small|tall
      · linarith only[b.n3,gate.short63,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,band.cap,band.cc,fee,pp,mn,p0,F128high0Price,cut,small]
      · have qfine128:=band.fine (by omega)
        linarith only[b.n3,gate.short63,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prF128fresh428,mark0,pp,mn,p2,cut,tall,qfine128]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.cross3,mark0,p1,F128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.short63,fine64,mark0,p0,fresh]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.cross3,mark0,fresh,F128high0Price,F128gapPrice]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.cross3,F128high0Price,F128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.cross3,mark0,p1,F128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.short41b,gate.short63,fine64,mark0,p0]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,fee,cut,gate.cross3,fine64,p2,fresh,F128gapPrice]
    · linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cc,fee,cut,gate.short41b,fine64,mark0,p2]
    · rcases band.over128 level hp with more69|more69
      · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
        · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,fee,pp,F128high0Price,cut,u70a,u70b,u70c,u70d]
        · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,fee,pp,F128high0Price,cut,u70a,u70b,u70c,u70d]
        · linarith only[b.n3,gate.short63,gate.cross15,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,pp,mn,F128high0Price,u70a,u70b]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prF128fresh428,pp,mn,F128high0Price,cut,u70b]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prF128fresh428,pp,mn,cut,more69,u70a]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prF128fresh428,F128high0Price,cut,u70a,u70c,band.mn]
        · linarith only[b.n3,gate.short63,gate.cross15,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,band.cc,fee,F128high0Price,cut,u70a,u70b,u70c,band.mn]
      · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
        · linarith only[b.n3,u70a,more69]
        · linarith only[b.n3,u70a,more69]
        · linarith only[b.n3,u70a,more69]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prF128fresh428,pp,mn,F128high0Price,cut,u70b]
        · have qfine128:=band.fine (by omega)
          linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prF128fresh428,pp,mn,cut,u70a,qfine128]
        · linarith only[b.n3,gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prF128fresh428,F128high0Price,cut,u70a,u70c,band.mn]
        · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,mn,F128high0Price,cut,more69,u70a,u70c]
    · left
      linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,fee,cut,gate.cross3,fine64,p2,fresh,F128gapPrice]
