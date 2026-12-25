import ProximityPrize.SubmissionBinaryLower.Fits65
import ProximityPrize.SubmissionBinaryLower.StableGuard63
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.Strong53


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteG64x0x60:Rules53 .g 64 ⟨246214661,109817879,-415363707,89907591,117774312,-74978513,-58835977,0,4202724,0,0,5000000000,-58425858,20,5303352,39673,4121495⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hv.2
  have F:=h.oddLimit
  have I:=h.q.hr
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.q.hX
  have N:=h.bi
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,N,I,B,h.so,A,un,J,Q,ezr,erz,kz,l,x,y]
  ·linarith only[lev,N,D,I,B,A,un,yn,J,Q,K,M,ezr,erz,t,y,F]
  ·linarith only[lev,N,D,I,B,A,yn,J,Q,K,M,ezr,erz,kz,t,y,F]
  ·linarith only[lev,N,D,I,B,A,yn,J,Q,K,M,ezr,erz,kz,t,y,F]
  ·linarith only[lev,N,D,I,A,J,Q,K,M,ez,ezr,erz,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,F,h.q.hK,B,K,A,un,uv,h.q.hc,M,D,I,hg,her,y,s0]
   ·linarith only[lev,J,F,h.q.hK,h.q.ha,B,K,A,un,uv,ue,h.q.hc,M,D,I,hg,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,J,F,re,K,A,un,uv,yn,cm,M,D,her,t,y,x,h.oddLimit,s0]
    ·linarith only[lev,N,J,F,h.q.ha,B,K,A,uv,h.q.hc,M,D,hg,her,t,y,x,s0]
   ·linarith only[lev,N,J,B,K,A,un,uv,cm,M,D,I,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,N,J,B,K,A,un,uv,cm,M,D,I,ef,gr,her,y2,l]
   ·linarith only[lev,N,J,B,K,A,un,uv,ue,cm,M,D,I,gr,her,z3,y]
  ·linarith only[lev,J,F,B,K,A,un,uv,ue,cm,M,D,I,ef,gr,her,y]
  ·linarith only[lev,N,J,F,B,K,A,uv,cm,M,D,I,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hi
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=N;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,I,A,uv,ue,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,re,I,A,uv,K,J,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,F,D,B,re,I,A,uv,K,J,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,re,I,A,uv,cm,J,hs,rv,lmu,l,x,y,g,s0]
    ·linarith only[lev,F,D,B,re,I,A,uv,cm,J,hs,rv,lmu,xmu,t,y,g,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,D,re,I,A,ut,ue,cm,J,hs,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=N;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,N,F,B,I,A,ut,cm,J,hs,rv,l,x,y,g,s07,s1]
     ·linarith only[lev,N,F,B,I,A,un,uv,cm,J,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,D,Q,B,I,A,uv,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,h.limit,s0]
   ·linarith only[lev,F,D,B,re,I,A,uv,K,J,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.bi
  have K:=h.q.hL
  have M:=h.q.hi
  have N:=h.vCases
  have Q:=h.q.hc
  have R:=h.so
  have S:=h.q.hp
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
   ·linarith only[lev,J,B,D,R,A,uv,Q,I,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,h.b0,B,D,R,A,uv,Q,I,K,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,J,B,D,R,A,uv,Q,I,F,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,M,J,B,D,R,A,uv,Q,I,K,F,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,J,B,D,R,A,un,uv,Q,I,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,B,D,R,A,ut,uv,Q,I,K,hg,high.eq,lm,la,y,t,x,s1]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[lev,h.b0,B,D,A,uv,Q,I,K,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,J,B,R,A,uv,Q,I,K,ie,high.eq,high.w2,la,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[lev,M,J,A,un,uv,cm,I,K,ie,high.eq,la,g,y,t,x,s0,s11]
   ·rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·linarith only[lev,J,B,h.q.ha,D,A,ut,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,J,A,ut,cm,I,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s3]
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,J,A,ut,cm,I,F,high.eq,lm,g,y,t,l,s0,s1,s3,s4,s5]
         ·linarith only[lev,J,D,A,ut,cm,I,F,high.eq,high.w5,lm,g,y,t,l,s0,s4,s5]
        ·linarith only[lev,J,A,ut,ay,cm,I,F,ie,high.eq,lm,g,y,t,l,s0,s1,s2,s4]
      ·rcases splitGap53 S (by decide) (21) with s3|s3
       ·linarith only[lev,J,B,D,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s2,s3]
       ·linarith only[lev,J,B,A,ut,cm,I,F,ie,high.w2,high.w5,g,y,t,l,s0,s3]
    ·have s06:1≤e:=by have:=M;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·linarith only[lev,J,B,D,A,ut,cm,I,F,high.eq,high.w2,g,y,t,l,s0,s01,s1]
     ·linarith only[lev,M,J,D,A,ut,uv,cm,I,F,high.eq,high.w2,g,y,t,l,s01,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·linarith only[lev,J,B,h.q.ha,D,A,ut,cm,I,K,F,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·linarith only[lev,J,B,A,ut,ay,cm,I,K,F,ie,high.eq,lm,g,y7,eq7,s0,s1,s2]
       ·linarith only[lev,J,B,D,A,ut,ya,cm,I,K,F,high.eq,high.w5,lm,g,y7,eq7,s0,s2]
     ·have s06:1≤e:=by have:=M;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·linarith only[lev,J,B,D,A,ut,cm,I,K,F,high.eq,high.w2,g,y7,eq7,s0,s01,s1]
      ·linarith only[lev,J,B,D,A,ut,cm,I,K,F,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1]
    ·linarith only[lev,J,B,D,R,A,un,uv,cm,I,K,F,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,J,B,D,R,A,uv,I,K,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,J,B,D,R,A,uv,I,F,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,J,B,D,A,ut,I,K,F,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=M;omega
     linarith only[lev,J,B,D,A,ut,I,K,F,high.eq,high.w2,g,cg,y,s0,s1,s11,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,M,J,B,D,R,A,uv,I,K,F,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,J,B,D,A,ut,I,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=M;omega
     linarith only[lev,J,B,D,A,ut,cm,I,high.eq,high.w2,g,y,s0,s02,s03,s1,s11,s13]
   ·linarith only[lev,J,B,D,R,A,ut,uv,cm,I,K,F,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,J,B,D,R,A,uv,I,K,F,hg,high.eq,high.w2,lm,la,g,cg,y]
theorem siteG64x1x60:Rules53 .g 64 ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,K,re,h.so,A,D,M,ezr,erz,kz,kwz,t,l,x,y,B]
  ·linarith only[lev,K,h.q.hv.1,h.q.hr,F,A,ut,ya,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hr,F,h.so,A,ur,yn,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hr,F,h.so,A,ur,yn,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.he.2,h.so,A,ue,D,M,I,J,ez,erz,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hc
  have M:=h.q.hi
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·linarith only[lev,N,F,h.q.hK,D,R,A,un,uv,K,Q,I,J,hg,y,B,s0,s1]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,N,F,h.q.hK,D,R,A,uk,K,Q,I,J,hg,her,y,B,s0,s2]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[lev,M,N,F,D,R,A,uv,ya,cm,Q,I,J,her,y,B,s0,s1,s21]
   ·linarith only[lev,M,N,D,R,A,un,uv,ue,ya,cm,Q,I,J,ef,her,y,B,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,M,N,D,R,A,un,uv,K,Q,I,hg,her,t,y,x,B,s0]
    ·linarith only[lev,M,N,F,R,A,uv,ya,K,cm,Q,I,ef,her,t,y,x,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,M,N,D,A,un,uv,K,Q,I,J,ef,her,t,y,x,B,s0]
    ·linarith only[lev,M,N,F,R,A,uv,ya,K,cm,Q,I,J,ef,her,t,y,B,s0]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0
    ·linarith only[lev,N,F,D,R,A,un,uv,K,Q,J,hg,ef,z2,y2,l,B,s0]
    ·linarith only[lev,M,N,F,h.q.ha,R,A,uv,ya,cm,Q,J,ef,her,z2,y2,l,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,M,N,D,R,A,un,uv,K,Q,I,J,hg,her,z3,y,B,s0]
    ·linarith only[lev,M,N,F,D,R,A,uv,ya,K,cm,Q,I,J,ef,her,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,N,F,D,A,un,uv,K,Q,I,J,hg,ef,her,j,y,B,s0]
   ·linarith only[lev,M,N,F,A,uv,ya,K,cm,Q,I,J,ie,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,M,N,D,A,un,uv,K,cm,Q,I,J,hw,ef,t,y,B,s0]
   ·linarith only[lev,M,N,D,A,un,uv,ya,K,Q,I,J,hg,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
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
    ·linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
    ·linarith only[lev,I,Q,D,J,A,un,uv,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,re,J,A,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
    ·linarith only[lev,F,I,Q,D,J,A,uv,N,K,hg,hs,rv,xmu,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,re,J,A,ue,ya,cm,K,h.q.hL,hs,rv,hX,lmu,y,g,B,s0]
    ·linarith only[lev,F,I,Q,D,J,A,uv,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,I,D,re,J,A,un,ue,cm,K,hk,l,x,y,g,B,s0,s1]
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·linarith only[lev,I,h.q.hv.1,D,J,A,ut,cm,K,hs,l,x,y,g,B,s1,s2,s3]
       ·linarith only[lev,I,D,J,A,ue,cm,K,hs,rv,hL,l,x,y,g,B,s0,s1,s3]
      ·linarith only[lev,I,D,re,J,A,ue,cm,K,hs,rv,hL,l,x,y,g,B,s0,s2]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,x,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,h.q.ha,D,J,A,un,uv,ya,N,K,h.q.hL,h.q.hX,hg,hs,rv,y,B,s0]
   ·linarith only[lev,F,I,D,J,A,un,uv,cm,K,hs,rv,hL,hX,lmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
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
   ·linarith only[lev,D,B,N,A,uv,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x,h.oddLimit]
   ·linarith only[lev,D,h.b0,B,N,A,uv,ya,M,I,J,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,D,K,B,N,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,h.b0,B,N,A,uv,ya,M,I,J,F,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,K,B,N,A,uv,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only[lev,D,h.b0,h.q.hv.1,B,A,ut,ya,M,I,J,hg,high.eq,lm,la,y,t,x,s2]
      ·linarith only[lev,D,h.b0,h.q.hv.1,B,N,A,ut,ya,M,I,J,hg,high.eq,la,y,t,x,s2]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,h.b0,B,A,ut,ya,M,I,J,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·linarith only[lev,D,K,h.q.hv.2,B,N,A,uv,ya,M,I,J,hg,high.eq,high.w2,y,t,x,s0]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (20) with s1|s1
     ·linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,D,K,A,ut,ya,cm,I,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s2,s3]
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,D,K,A,ut,cm,I,F,high.eq,lm,g,y,t,l,s0,s1,s2,s3,s5]
         ·linarith only[lev,D,K,B,A,ut,cm,I,F,high.eq,high.w5,lm,g,y,t,l,s0,s2,s5]
        ·linarith only[lev,K,B,A,ut,ya,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s1,s2,s4]
      ·rcases splitGap53 R (by decide) (21) with s3|s3
       ·linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s2,s3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s4|s4
        ·rcases step53 a (4) with s5|s5
         ·rcases step53 e 0 with s6|s6
          ·linarith only[lev,D,K,A,ut,ya,cm,I,F,high.eq,high.w5,lm,g,y,t,l,s0,s3,s6]
          ·linarith only[lev,D,K,A,ut,ya,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s0,s3,s6]
         ·linarith only[lev,D,K,B,A,uv,ya,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s0,s3,s5]
        ·linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s0,s3,s4]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·linarith only[lev,D,K,A,ut,ya,cm,I,J,F,high.eq,high.w5,lm,g,y7,eq7,s0,s1,s2]
       ·linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.eq,high.w5,lm,g,y7,eq7,s0,s2]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,K,B,N,A,un,uv,ya,cm,I,J,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,K,B,N,A,uv,ya,I,J,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,K,B,N,A,uv,ya,I,F,high.w2,high.w5,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,K,h.q.ha,B,A,av,ya,I,J,F,high.eq,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,I,J,F,high.w2,high.w5,lm,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,K,B,N,A,uv,ya,I,J,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,h.b0,B,N,A,ut,ya,I,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03]
   ·linarith only[lev,D,K,h.q.hv.2,B,N,A,uv,ya,cm,I,J,F,high.eq,high.w2,high.w5,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,K,B,N,A,uv,ya,cm,I,J,F,high.w2,high.w5,lm,la,cg,y,h.oddLimit]
theorem siteG64x2x60:Rules53 .g 64 ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩:=by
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
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,B,J,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,B,J,A,un,ue,yn,D,K,F,I,ezr,erz,t,y,h.oddLimit]
  ·linarith only[lev,B,J,A,un,D,K,F,I,ez,ezr,erz,kz,kwz,t,y]
  ·linarith only[lev,B,J,A,un,D,K,F,I,ez,ezr,erz,kz,kwz,t,y]
  ·linarith only[lev,B,J,h.q.he.2,A,D,K,F,I,ez,ezr,erz,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,N,h.q.hK,B,K,A,un,uv,h.q.hc,M,D,I,hg,her,y,s0]
   ·linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,ue,h.q.hc,M,D,I,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,J,B,K,A,un,uv,ue,cm,M,D,ef,her,y,x,s0]
    ·linarith only[lev,F,J,N,h.q.ha,B,K,A,uv,h.q.hc,M,D,hg,her,t,y,x,s0]
   ·linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,I,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,I,ef,gr,her,y2,l]
   ·linarith only[lev,F,J,B,K,A,un,uv,ue,cm,M,D,I,gr,her,z3,y]
  ·linarith only[lev,F,J,B,K,A,un,uv,ue,cm,M,D,I,ef,gr,her,y]
  ·linarith only[lev,F,J,N,B,K,A,uv,cm,M,D,I,ef,gr,her,t,y]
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
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,un,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,D,F,B,I,A,un,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,K,J,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,D,F,N,B,I,A,uv,K,J,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,cm,J,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,D,F,B,I,A,uv,ue,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,F,B,re,I,A,un,ue,cm,J,hk,l,x,y,g,s0,s1]
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·linarith only[lev,F,h.q.hv.1,B,I,A,ut,cm,J,hs,l,x,y,g,s1,s2,s3]
       ·linarith only[lev,D,F,B,I,A,ue,cm,J,hs,hL,l,x,y,g,s0,s1,s3]
      ·linarith only[lev,F,B,re,I,A,ut,ue,cm,J,hs,l,x,y,g,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,D,F,B,I,A,ut,cm,J,hs,rv,l,x,y,g,s07,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·linarith only[lev,D,F,N,B,I,A,uv,cm,J,hk,l,x,y,g,s1,s3]
       ·linarith only[lev,F,N,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s1,s3]
      ·linarith only[lev,D,F,N,B,I,A,uv,ya,cm,J,hs,l,x,y,g,s01,s1,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,F,Q,B,I,A,un,uv,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,F,B,I,A,un,uv,cm,J,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hv.2
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.q.hp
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
   ·linarith only[lev,D,U,B,N,A,uv,Q,I,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,U,M,B,N,A,uv,Q,I,J,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,U,M,B,N,A,uv,Q,I,F,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,D,U,M,B,N,A,uv,Q,I,J,F,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,D,U,B,N,A,un,uv,Q,I,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,U,B,N,A,ut,Q,I,J,hg,high.eq,la,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,U,M,B,A,uv,Q,I,J,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,K,B,N,A,uv,Q,I,J,high.eq,lm,la,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,K,B,A,un,uv,cm,I,J,high.eq,la,g,y,t,x,s0,s11]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·linarith only[lev,D,K,B,A,ut,av,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,D,K,A,uv,cm,I,F,high.w2,high.w5,lm,la,g,y,t,l,s0,s3]
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,D,K,A,ut,cm,I,F,high.eq,lm,g,y,t,l,s0,s1,s3,s5]
         ·rcases splitGap53 S (by decide) (21) with s6|s6
          ·linarith only[lev,K,B,A,ut,cm,I,F,high.eq,high.w5,lm,y,t,l,s0,s4,s5,s6]
          ·linarith only[lev,D,K,B,A,ut,cm,I,F,high.w2,high.w5,g,y,t,l,s0,s6]
        ·linarith only[lev,K,B,A,ut,ay,cm,I,F,high.eq,lm,g,y,t,l,s0,s1,s2,s4]
      ·linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.eq,high.w5,lm,g,y,t,l,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·linarith only[lev,D,K,B,A,ut,cm,I,F,high.w2,high.w5,g,y,t,l,s0,s1]
     ·linarith only[lev,D,K,B,A,un,uv,cm,I,F,high.eq,high.w2,g,y,t,l,s01,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·linarith only[lev,D,K,B,A,ut,av,cm,I,J,F,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 a (0) with s3|s3
        ·rcases step53 e 0 with s4|s4
         ·linarith only[lev,D,K,A,uv,cm,I,J,F,high.w2,high.w5,la,g,y7,eq7,s0,s3,s4]
         ·linarith only[lev,D,K,A,ut,cm,I,J,F,high.eq,lm,g,y7,eq7,s0,s1,s3,s4]
        ·linarith only[lev,D,K,B,A,ut,cm,I,J,F,high.eq,high.w5,lm,g,y7,eq7,s0,s3]
       ·linarith only[lev,K,M,B,A,ut,ya,cm,I,J,F,high.w2,high.w5,lm,g,y7,eq7,s0,s1,s2]
     ·have s06:1≤e:=by have:=D;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·linarith only[lev,D,K,B,A,ut,cm,I,J,F,high.w2,high.w5,g,y7,eq7,s0,s1]
      ·linarith only[lev,D,K,M,B,A,uv,cm,I,J,F,high.eq,high.w2,g,y7,eq7,s01,s1]
    ·linarith only[lev,D,K,B,N,A,un,uv,cm,I,J,F,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,K,M,B,N,A,uv,I,J,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,K,M,B,N,A,uv,I,F,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,K,h.q.ha,B,A,av,I,J,F,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,I,J,F,high.eq,high.w2,high.w5,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,K,M,B,N,A,uv,I,J,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,K,B,N,A,uv,I,high.eq,hw,high.w2,lm,la,g,cg,y,s02,s03]
   ·linarith only[lev,D,K,B,N,A,uv,cm,I,J,F,high.eq,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,K,B,N,A,uv,I,J,F,high.eq,hw,high.w2,lm,la,g,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 44000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseG64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mark0:=prices ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64high0x64⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mark1:=prices ⟨35266273,2633261,-30632811,6883357,8433648,-5457365,-4396366,0,270375,50,0,5000000000,-4176762,20,348011,0,309419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64range0x64⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨246214661,109817879,-415363707,89907591,117774312,-74978513,-58835977,0,4202724,0,0,5000000000,-58425858,20,5303352,39673,4121495⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,mark0,mark1,p1]
    · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p2,fee,mark0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p8,b.p12,b.p13,b.p14,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le,cut,mark1,p0,p1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,mark0,mark1,p1]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p1,p2,band.cc,band.xx,fee,b.hz,b.n3,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,ri,le,b.r1,b.r2,b.r3,band.zn,cut,band.cap,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
    · linarith only[b.hz,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p2,fee,mark1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p8,b.p12,b.p13,b.p14,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,ri,le,cut,mark0,p0,p1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,mark0,mark1,p1]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,mark0,mark1,p1]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p2,fee,cut,mark0,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,mark1,p0,p1]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,mark0,mark1,p1]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p1,p2,band.cc,band.xx,fee,b.hz,b.n3,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,ri,le,b.r1,b.r2,b.r3,band.zn,cut,band.cap,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cap,band.cc,band.xx,p2,fee,cut,mark1,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n1,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,b.r3,band.zn,ri,le,mark0,p0,p1]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,cut,band.cap,p0,p1,p2,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,mark0,mark1]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.n3,b.p12,b.p13,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,b.r3,band.cap,band.zn,ri,le,mark0,mark1,p1]
