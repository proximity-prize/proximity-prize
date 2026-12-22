import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
section
theorem siteP128x0x60 {P:ℤ} (hp:128≤P):Rules53 .p P ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.bi
  have I:=h.so
  have J:=h.q.hX
  have K:=h.cz
  have M:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·linarith only[lev,F,re,I,A,un,B,K,ezr,erz,t,l,x,y,s0]
   ·linarith only[lev,F,re,I,A,ut,B,K,ez,ezr,erz,t,l,x,y,s0]
  ·linarith only[lev,F,I,A,ue,cm,K,ez,ezr,erz,kwz,t,l,x,qz,y]
  ·linarith only[lev,F,h.q.hv.2,h.q.hr,re,I,A,ut,B,K,D,J,ezr,erz,t,y]
  ·linarith only[lev,F,I,A,ue,B,cm,D,J,ez,ezr,erz,kwz,t,qz,y]
  ·linarith only[lev,F,h.q.hv.2,re,I,A,B,K,D,J,ez,ezr,erz,kz,t,y]
  ·linarith only[lev,F,M,I,A,ue,B,K,D,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,F,M,I,A,ue,B,cm,D,J,ez,erz,kz,kwz,qz,y]
  ·linarith only[lev,h.q.hi,F,M,I,A,uv,B,K,D,J,ez,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hv.2
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,D,h.q.hK,K,A,un,uv,ue,yn,cm,M,I,F,her,y,B,s0]
   ·linarith only[lev,J,D,h.q.ha,K,A,un,uv,ue,yn,cm,M,I,F,her,t,y,B,s0]
  ·linarith only[lev,h.q.hi,J,K,A,un,uv,yn,cm,M,I,F,ie,gr,her,j,y,B]
  ·rcases hf with s0|s0
   ·linarith only[lev,J,D,K,A,un,uv,yn,h.q.hc,cm,M,F,her,t,l,y,B,s0]
   ·linarith only[lev,h.q.hi,J,D,h.q.he.2,K,A,un,av,h.q.hc,M,F,hg,her,t,l,y,s0]
  ·linarith only[lev,h.q.hi,J,D,K,A,uv,cm,M,I,F,ie,ef,gr,her,t,y]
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
    ·linarith only[lev,I,B,N,D,re,J,A,uv,cm,K,hs,rv,lmu,xmu,x,y,g,s0]
    ·linarith only[lev,I,B,D,re,J,A,uv,F,cm,K,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,B,re,J,A,ue,cm,K,hs,rv,hL,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     linarith only[lev,I,B,D,J,A,ut,ue,cm,K,hs,rv,l,x,y,g,s03]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,B,N,D,J,A,uv,F,K,h.q.hL,h.q.hX,hg,hs,rv,y,h.limit,s0]
   ·linarith only[lev,I,B,D,re,J,A,uv,F,K,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.bi
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.q.hi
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
   ·linarith only[lev,K,B,D,M,A,uv,N,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,K,B,D,M,A,uv,N,J,I,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,B,M,A,un,uv,N,J,F,hg,ie,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,Q,K,B,M,A,uv,N,J,I,F,hg,ie,high.eq,high.w2,la,y,t]
   ·linarith only[lev,Q,K,B,M,A,uv,N,J,hg,ie,high.eq,high.w2,la,y,t,l,x]
   ·linarith only[lev,K,B,M,A,un,uv,N,J,I,hg,ie,high.eq,high.w2,la,y,t,x]
   ·linarith only[lev,K,B,D,M,A,uv,cm,J,F,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,K,B,D,A,ut,cm,J,I,F,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=Q;omega
      linarith only[lev,K,B,D,A,ut,cm,J,I,F,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,K,B,D,M,A,uv,cm,J,I,F,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,K,B,D,M,A,uv,J,I,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,K,B,D,M,A,uv,J,F,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·linarith only[lev,K,B,D,M,A,ut,uv,J,I,F,high.w2,high.w5,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,Q,K,B,D,M,A,uv,J,I,F,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,K,B,M,A,ut,J,ie,high.eq,lm,la,g,cg,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=Q;omega
     linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,la,g,y,s0,s02,s03,s11,s13]
   ·linarith only[lev,K,B,D,M,A,uv,cm,J,I,F,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,K,B,D,M,A,uv,N,cm,J,I,F,high.eq,high.w2,lm,la,cg,y]
theorem siteP128x1x60 {P:ℤ} (hp:128≤P):Rules53 .p P ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.hv.1
  have N:=h.so
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,K,M,re,h.q.hs,N,A,uk,D,Q,erz,t,l,x,y,B]
  ·linarith only[lev,K,M,re,h.q.hs,N,A,uk,D,ez,erz,t,l,x,qz,y,B]
  ·linarith only[lev,K,M,h.q.hr,h.q.he.1,A,ut,ya,D,Q,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hK,F,re,N,A,ue,D,I,J,erz,kwz,t,qz,y,B]
  ·linarith only[lev,K,h.q.hK,F,re,N,A,ue,D,cm,Q,I,J,erz,t,y,B]
  ·linarith only[lev,K,F,N,A,ue,D,Q,I,ez,erz,kz,kwz,t,x,y,B]
  ·linarith only[lev,K,F,N,A,ue,D,I,J,ez,erz,kz,kwz,t,qz,y,B]
  ·linarith only[lev,K,F,N,A,ue,D,Q,I,J,ez,ezr,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.cz
  have N:=h.bi
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,F,D,Q,A,un,uv,J,cm,M,K,I,ef,her,t,y,B,s0]
   ·linarith only[lev,F,N,D,Q,A,un,uv,ue,ya,cm,M,K,I,ef,her,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,D,Q,A,un,uv,J,M,K,I,hg,ef,her,j,y,B,s0]
   ·linarith only[lev,F,N,h.q.hv.2,D,A,uv,ya,J,cm,M,K,I,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,N,D,Q,A,un,uv,J,M,I,hg,ef,her,l,y,B,s0]
   ·linarith only[lev,F,N,h.q.hv.2,D,A,uv,ya,J,cm,M,I,ef,her,t,l,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,N,D,Q,A,un,uv,J,M,K,I,hg,ef,her,y,B,s0]
   ·linarith only[lev,F,N,D,A,un,uv,ya,J,cm,M,K,I,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hc
  have N:=h.cz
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
    ·linarith only[lev,F,I,h.q.ha,D,J,A,un,ue,ya,K,N,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,I,D,J,A,un,uv,K,N,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,re,J,A,ue,ya,K,N,hg,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,F,I,h.q.hv.2,D,J,A,uv,K,N,hg,hs,rv,xmu,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,re,J,A,ue,ya,cm,N,hs,rv,lmu,xmu,x,y,g,B,s0]
    ·linarith only[lev,F,I,h.q.hv.2,D,J,A,uv,K,N,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,D,re,J,A,un,ue,cm,N,hs,hL,l,x,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,N,hs,rv,l,x,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,h.q.ha,D,J,A,ue,ya,K,N,h.q.hL,h.q.hX,hg,hs,rv,hX,y,B,s0]
   ·linarith only[lev,F,I,D,J,A,un,uv,cm,N,hs,rv,hX,lmu,xmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
  have Q:=h.bi
  have R:=h.vCases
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
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,J,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,J,F,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,J,hg,high.eq,high.w2,lm,la,y,t,x]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,Q,h.q.ha,B,A,av,ya,cm,I,F,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,Q,B,A,ut,ya,cm,I,F,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,D,Q,h.q.ha,B,A,av,ya,cm,I,J,F,high.eq,high.w5,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,B,A,ut,ya,cm,I,J,F,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,Q,B,K,A,un,uv,ya,cm,I,J,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,N,B,K,A,uv,ya,I,J,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,N,B,K,A,uv,ya,I,F,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·linarith only[lev,D,Q,B,K,A,un,uv,ya,I,J,F,high.eq,high.w2,high.w5,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,N,B,K,A,uv,ya,I,J,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,Q,B,K,A,ut,ya,cm,I,high.eq,lm,la,g,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,B,A,ut,ya,I,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03,s11,s13]
   ·linarith only[lev,D,Q,h.q.hv.2,B,K,A,uv,ya,cm,I,J,F,high.w2,high.w5,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,Q,B,K,A,uv,ya,cm,I,J,F,high.w2,high.w5,lm,la,cg,y,h.oddLimit]
end
section
theorem siteP64x0x60:Rules53 .p 64 ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.bi
  have I:=h.so
  have J:=h.q.hX
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.q.he.2
  have Q:=h.q.hr
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·linarith only[lev,F,re,I,A,un,B,M,ezr,erz,l,x,y,s0,s1]
    ·linarith only[lev,F,Q,re,I,A,B,M,ez,ezr,erz,t,l,x,y,s1]
   ·linarith only[lev,F,re,I,A,B,M,ez,ezr,erz,kz,t,l,x,y,s0]
  ·linarith only[lev,F,Q,re,I,A,B,cm,ez,ezr,erz,kz,l,x,qz,y]
  ·linarith only[lev,F,K,Q,h.q.he.1,I,A,ut,B,M,D,J,ezr,erz,t,y]
  ·linarith only[lev,F,K,re,I,A,B,cm,D,J,ez,ezr,erz,kz,qz,y]
  ·linarith only[lev,F,K,Q,h.q.he.1,I,A,B,M,D,J,ezr,erz,kz,t,y]
  ·linarith only[lev,F,N,I,A,ue,B,M,D,ez,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,F,K,re,I,A,B,cm,D,J,ez,ezr,erz,kz,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
   ·linarith only[lev,F,N,I,A,ut,B,M,D,J,ez,kz,kwz,t,y,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,F,N,I,A,uv,B,M,D,J,ez,ezr,kz,y,s0,s1]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,F,I,A,ut,uv,B,M,D,J,ez,kz,t,y,s0,s16]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.oddLimit
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.bi
  have K:=h.cz
  have M:=h.so
  have N:=h.q.ha
  have Q:=h.q.hi
  have R:=h.q.hL
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,B,h.q.hK,M,A,un,uv,yn,I,cm,K,R,F,her,y,D,s0]
   ·linarith only[lev,J,B,N,M,A,un,uv,yn,I,cm,K,R,F,her,t,y,D,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,J,B,M,A,un,uv,yn,I,cm,K,R,F,her,j,y,D,s0]
   ·linarith only[lev,Q,J,B,N,M,A,uv,yn,I,cm,K,R,F,her,j,y,D,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,J,B,M,A,un,uv,yn,I,cm,K,F,her,t,l,y,D,s0]
   ·rcases splitGap53 h.q.hp (by decide) (32) with s1|s1
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,J,M,A,ut,uv,I,cm,K,F,ie,ef,gr,her,l,y,s2]
     ·have s26:1≤e:=by have:=Q;omega
      linarith only[lev,J,B,h.q.he.2,M,A,ut,I,K,F,hg,t,l,y,s0,s1,s21,s23]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,Q,J,B,N,M,A,uv,cm,K,F,ie,t,l,y,s0,s1,s2]
     ·linarith only[lev,J,B,N,M,A,un,uv,yn,K,F,ie,her,t,l,y,D,s0,s1,s21]
     ·linarith only[lev,Q,J,B,N,M,A,uv,yn,K,F,ie,her,t,l,y,D,s0,s1,s21]
     ·linarith only[lev,Q,J,B,N,M,A,uv,I,K,F,ie,her,t,l,y,s0,s1,s21]
  ·linarith only[lev,Q,J,B,A,uv,cm,K,R,F,ie,hw,ef,gr,her,t,y]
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
    ·linarith only[lev,I,B,N,D,re,J,A,uv,cm,K,hs,rv,lmu,xmu,x,y,g,s0]
    ·linarith only[lev,I,B,D,re,J,A,uv,F,cm,K,hs,rv,lmu,xmu,t,y,s0]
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
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.q.hi
  have R:=h.q.hp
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
   ·linarith only[lev,I,B,D,M,A,uv,N,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,I,B,D,M,A,uv,N,J,F,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,I,h.q.hv.1,B,M,A,ut,N,J,K,hg,ie,high.eq,hw,la,y,t,l]
   ·linarith only[lev,Q,I,B,M,A,uv,N,J,F,K,hg,ie,high.eq,high.w2,la,y,t]
   ·rcases splitGap53 R (by decide) (25) with s0|s0
    ·linarith only[lev,I,B,D,A,ut,uv,av,N,J,hg,high.eq,la,y,t,l,x,s0]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,I,M,A,uv,N,J,hg,ie,high.eq,high.w2,la,y,t,l,x,s0,s1]
     ·have s16:1≤e:=by have:=Q;omega
      linarith only[lev,Q,I,A,un,uv,cm,J,ie,high.eq,la,g,y,t,l,x,s0,s11]
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,I,B,M,A,ut,uv,N,J,F,hg,ie,high.eq,la,y,t,x,s1]
     ·have s16:1≤e:=by have:=Q;omega
      linarith only[lev,I,B,D,A,ut,av,N,J,F,hg,high.eq,la,y,t,x,s0,s11]
    ·linarith only[lev,Q,I,B,M,A,uv,cm,J,F,ie,high.eq,la,g,y,t,x,s0]
   ·linarith only[lev,I,B,D,M,A,un,uv,cm,J,K,high.w2,high.w5,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·linarith only[lev,I,B,h.q.ha,D,A,ut,cm,J,F,K,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 e 0 with s3|s3
        ·linarith only[lev,I,A,ut,cm,J,F,K,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s3]
        ·rcases step53 i 0 with s4|s4
         ·linarith only[lev,I,A,ut,cm,J,F,K,high.eq,high.w2,lm,g,y7,eq7,s0,s1,s3,s4]
         ·linarith only[lev,I,A,ut,ay,cm,J,F,K,ie,high.eq,lm,g,y7,eq7,s0,s1,s2,s4]
       ·rcases splitGap53 R (by decide) (21) with s3|s3
        ·linarith only[lev,I,B,D,A,ut,ya,cm,J,F,K,high.eq,high.w5,lm,y7,eq7,s0,s2,s3]
        ·linarith only[lev,I,B,A,ut,cm,J,F,K,ie,high.w2,high.w5,g,y7,eq7,s0,s3]
     ·have s06:1≤e:=by have:=Q;omega
      rcases splitGap53 R (by decide) (21) with s1|s1
      ·linarith only[lev,I,B,D,A,ut,cm,J,F,K,high.eq,high.w2,g,y7,eq7,s0,s01,s1]
      ·linarith only[lev,I,B,A,ut,cm,J,F,K,ie,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1]
    ·linarith only[lev,I,B,D,M,A,un,uv,cm,J,F,K,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,I,B,D,M,A,uv,J,F,K,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,I,B,D,M,A,uv,J,K,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·linarith only[lev,I,B,D,M,A,ut,uv,J,F,K,high.w2,high.w5,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,Q,I,B,D,M,A,uv,J,F,K,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (63) with s2|s2
     ·linarith only[lev,I,B,D,A,ut,av,J,high.eq,high.w2,lm,la,g,cg,y,s02,s03,s2]
     ·linarith only[lev,I,B,M,A,ut,cm,J,ie,high.eq,lm,la,y,s0,s02,s03,s1,s2]
    ·have s16:1≤e:=by have:=Q;omega
     rcases splitGap53 R (by decide) (64) with s2|s2
     ·linarith only[lev,I,D,A,ut,cm,J,high.eq,high.w2,la,y,s0,s02,s03,s1,s11,s13,s2]
     ·linarith only[lev,I,B,M,A,un,uv,cm,J,ie,high.eq,high.w2,la,g,y,s02,s03,s2]
   ·linarith only[lev,I,B,D,M,A,ut,uv,cm,J,F,K,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,I,B,D,M,A,uv,N,cm,J,F,K,high.eq,high.w2,lm,la,cg,y]
theorem siteP64x1x60:Rules53 .p 64 ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.he.2
  have N:=h.cz
  have Q:=h.so
  have R:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·rcases R with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,I,re,Q,A,D,N,ezr,erz,kz,l,x,y,B,s0,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,I,A,un,ya,D,N,ez,ezr,erz,kz,l,x,y,B,s0,s21,s27]
    ·linarith only[lev,F,I,Q,A,uv,D,N,ez,erz,kz,l,x,y,B,s0,s1]
   ·linarith only[lev,F,I,A,un,D,N,ez,ezr,erz,kz,t,l,x,y,B,s0]
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·rcases R with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,I,re,Q,A,D,ez,ezr,erz,kwz,l,x,qz,y,B,s0,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,I,A,un,ya,D,ez,ezr,erz,kz,l,x,qz,y,B,s0,s21,s27]
    ·linarith only[lev,F,I,M,Q,A,uv,D,cm,ez,erz,l,x,qz,y,B,s0,s1]
   ·linarith only[lev,F,I,A,un,D,ez,ezr,erz,kz,t,l,x,qz,y,B,s0]
  ·linarith only[lev,I,h.q.hv.2,h.q.he.1,A,un,uv,yn,D,N,J,K,erz,kz,t,y,B]
  ·linarith only[lev,F,I,A,D,cm,J,K,ez,ezr,erz,kz,kwz,t,qz,y,B]
  ·linarith only[lev,F,I,A,D,cm,N,J,K,ez,ezr,erz,kz,kwz,t,y,B]
  ·linarith only[lev,F,I,M,A,ue,D,N,J,ez,erz,kz,t,x,y,B]
  ·linarith only[lev,F,I,M,A,ue,D,J,K,ez,erz,kz,t,qz,y,B]
  ·rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
   ·linarith only[lev,I,M,Q,A,ut,D,N,J,K,ez,kz,kwz,t,y,B,s0]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases step53 w (0) with s2|s2
     ·linarith only[lev,F,I,Q,A,ut,D,N,J,K,ez,t,y,B,s0,s1,s2]
     ·linarith only[lev,F,I,M,Q,A,ut,D,N,J,K,ez,t,y,B,s0,s2]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,F,I,Q,A,uv,ya,D,N,J,K,ez,erz,kz,y,s0,s11,s16]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.q.hL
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
   ·linarith only[lev,F,M,D,Q,A,un,uv,J,N,K,I,hg,her,t,y,B,s0]
   ·linarith only[lev,F,M,D,Q,A,un,uv,ue,ya,cm,N,K,I,ef,her,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,M,D,Q,A,un,uv,J,N,K,I,hg,her,j,y,B,s0]
   ·linarith only[lev,F,M,h.q.hv.2,D,A,uv,ya,J,cm,N,K,I,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,M,D,Q,A,un,uv,J,N,I,hg,ef,her,l,y,B,s0]
   ·linarith only[lev,F,M,h.q.hv.2,D,A,uv,ya,J,cm,N,I,ef,her,t,l,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,M,D,Q,A,un,uv,J,N,K,I,hg,ef,her,y,B,s0]
   ·linarith only[lev,F,M,D,A,un,uv,ya,J,cm,N,K,I,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.oddLimit
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.hv.2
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
    ·linarith only[lev,F,I,h.q.ha,B,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,xmu,t,y,D,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,B,re,J,A,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,F,I,Q,B,J,A,uv,N,K,hg,hs,rv,xmu,t,l,y,D,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,B,re,J,A,ue,ya,cm,K,hs,rv,lmu,xmu,x,y,g,D,s0]
    ·linarith only[lev,F,I,Q,B,J,A,uv,N,K,hg,hs,rv,lmu,xmu,t,y,D,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·linarith only[lev,I,B,re,J,A,un,ue,cm,K,hk,l,x,y,g,D,s0,s2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·linarith only[lev,I,h.q.hv.1,B,J,A,ut,cm,K,hs,l,x,y,g,D,s1,s2,s3]
       ·linarith only[lev,F,I,B,J,A,ue,cm,K,hs,hL,l,x,y,g,D,s0,s2,s3]
     ·rcases step53 w (1) with s2|s2
      ·linarith only[lev,I,re,J,A,ut,cm,K,ie,hk,l,x,y,g,D,s0,s1,s2]
      ·linarith only[lev,I,Q,B,re,J,A,ut,cm,K,hk,l,x,y,g,D,s0,s2]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,F,I,B,J,A,ut,ya,cm,K,hs,rv,l,x,y,g,s01,s07,s1]
     ·linarith only[lev,F,I,B,J,A,un,uv,ya,cm,K,hs,rv,l,x,y,g,s01,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,h.q.ha,B,J,A,un,ue,ya,N,K,h.q.hL,hg,hs,rv,hL,hX,y,s0]
   ·linarith only[lev,F,I,B,J,A,un,uv,cm,K,hs,rv,hX,lmu,xmu,g,y,D,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.q.hX
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.vCases
  have R:=h.q.hp
  have S:=h.oddLimit
  have U:=h.q.hv.2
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
   ·linarith only[lev,J,B,M,A,uv,N,F,hg,high.eq,hw,high.w2,lm,la,y,t,l,x,S]
   ·linarith only[lev,D,B,M,A,uv,ya,N,F,I,hg,high.eq,hw,high.w2,la,y,t,x,S]
   ·linarith only[lev,D,J,B,M,A,uv,ya,N,F,K,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,J,U,B,M,A,uv,ya,N,F,I,K,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,D,J,B,M,A,un,uv,ya,N,F,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only[lev,D,h.b0,B,M,A,ut,N,F,I,hg,high.eq,la,y,t,x,s0,s1,s2]
      ·linarith only[lev,D,J,B,M,A,ut,ya,N,F,I,hg,high.eq,la,y,t,x,s1,s2]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,h.b0,B,M,A,ut,ya,N,F,I,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,J,B,M,A,uv,ya,N,F,I,hg,high.eq,lm,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,h.b0,B,A,un,uv,ya,cm,F,I,high.eq,la,g,y,t,x,s0,s11]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,J,h.q.ha,B,A,av,ya,cm,F,K,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,J,B,A,ut,ya,cm,F,K,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·linarith only[lev,D,J,B,A,ut,ya,cm,F,I,K,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 e 0 with s3|s3
        ·linarith only[lev,D,J,A,uv,cm,F,I,K,high.w2,high.w5,lm,la,g,y7,eq7,s0,s2,s3]
        ·rcases step53 i 0 with s4|s4
         ·rcases step53 a (0) with s5|s5
          ·linarith only[lev,D,J,A,ut,cm,F,I,K,high.eq,lm,g,y7,eq7,s0,s1,s2,s3,s5]
          ·linarith only[lev,D,J,B,A,ut,cm,F,I,K,high.eq,high.w5,lm,g,y7,eq7,s0,s2,s5]
         ·linarith only[lev,J,B,A,ut,cm,F,I,K,high.eq,high.w5,lm,g,y7,eq7,s0,s1,s2,s4]
       ·rcases splitGap53 R (by decide) (21) with s3|s3
        ·linarith only[lev,J,U,B,A,ut,ya,cm,F,I,K,high.w5,lm,g,y7,eq7,s0,s2,s3]
        ·linarith only[lev,D,J,B,A,ut,ya,cm,F,I,K,high.eq,high.w5,lm,g,y7,eq7,s0,s3]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,J,B,A,ut,ya,cm,F,I,K,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,J,B,M,A,un,uv,ya,cm,F,I,K,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,J,B,M,A,uv,ya,F,I,K,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,J,B,M,A,uv,ya,F,K,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,J,B,A,ut,ya,F,I,K,high.w2,high.w5,lm,la,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,J,B,A,ut,ya,F,I,K,high.eq,high.w2,high.w5,la,g,cg,y,s0,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,J,B,M,A,uv,ya,F,I,K,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (63) with s2|s2
     ·linarith only[lev,D,J,B,A,ut,ya,F,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s1,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
      ·rcases step53 a (2) with s4|s4
       ·rcases step53 i 0 with s5|s5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
         ·rcases step53 e 0 with s7|s7
          ·linarith only[lev,D,J,A,uv,F,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s1,s2,s4,s6,s7]
          ·linarith only[lev,D,J,M,A,ut,ay,cm,F,high.eq,g,y,s0,s02,s03,s1,s2,s6,s7]
         ·rcases splitGap53 R (by decide) (64) with s7|s7
          ·linarith only[lev,J,B,M,A,ut,ya,F,lm,g,cg,y,s0,s02,s03,s1,s5,s6,s7]
          ·linarith only[lev,D,J,B,M,A,ut,cm,F,high.w5,lm,la,y,s0,s02,s03,s1,s3,s7]
        ·linarith only[lev,J,B,M,A,ut,ya,cm,F,high.w5,lm,cg,y,s0,s02,s03,s1,s2,s5]
       ·linarith only[lev,D,J,B,M,A,ut,F,high.eq,lm,g,cg,y,s0,s02,s03,s1,s3,s4]
      ·linarith only[lev,D,J,B,M,A,ut,ya,F,high.eq,high.w5,g,cg,y,s0,s02,s03,s1,s3]
    ·have s16:1≤e:=by have:=D;omega
     rcases splitGap53 R (by decide) (64) with s2|s2
     ·linarith only[lev,D,J,B,A,ut,ya,F,high.eq,high.w2,cg,y,s0,s02,s03,s1,s11,s13,s2]
     ·linarith only[lev,D,J,B,A,un,uv,ya,cm,F,high.eq,high.w2,la,g,y,s02,s03,s11,s2]
   ·linarith only[lev,D,J,U,B,M,A,uv,ya,cm,F,I,K,high.eq,high.w2,high.w5,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,J,B,M,A,uv,ya,cm,F,I,K,high.eq,high.w2,lm,la,cg,y,S]
