import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpG256r2117 {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨100000060,100000060,-280244339,61754113,78368246,-50144436,-38245947,4,2616473,0,0,1200000090,-41033020,10,3876973,194915,2792929⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  have M:=h.oddLimit
  have N:=h.q.hr
  have Q:=h.q.hv.1
  have R:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev; split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.pay.pole.1,K,un,yn,ezr,erz,kz,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pole.1,K,M,uv,yn,ezr,erz,kz,t,y,s0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pole.1,K,M,un,yn,lev,ezr,erz,kz,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,K,M,un,yn,lev,ezr,erz,t,y,s01]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,K,M,un,yn,lev,ezr,erz,t,y,s01]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,K,M,un,yn,lev,ezr,erz,t,y,s01]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.q.ha,h.pay.pole.1,K,yn,lev,ezr,erz,kz,t,y,s1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pole.1,K,M,un,yn,ezr,erz,kz,t,y,s1]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.pay.pole.1,K,yn,ezr,erz,kz,t,y,s2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,h.limit,K,yn,ezr,erz,kz,t,y,s2,s3]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.pay.pole.1,K,yn,ezr,erz,kz,t,y,s2,s22,s27]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.q.ha,h.pay.pole.1,K,yn,lev,ezr,erz,kz,t,y,s1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pole.1,K,M,un,yn,ezr,erz,kz,t,y,s1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,K,M,un,yn,lev,ezr,erz,t,y,s01]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pole.1,K,M,un,yn,lev,ezr,erz,kz,t,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.pole.1,K,M,un,yn,lev,ezr,erz,kz,t,y]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pole.1,K,un,uv,yn,lev,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hi
  have K:=h.q.hX
  have M:=h.pay.pos
  have N:=h.cz
  have Q:=h.so
  have R:=h.q.ha
  have S:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev; split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.b0,h.so,h.pay.pole.1,hg,N,un,uv,yn,lev,her,y,s0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.so,h.pay.pole.1,hg,N,uv,ue,yn,lev,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pole.1,h.limit,N,un,uv,ue,yn,lev,her,t,y,s0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pole.1,hg,N,un,uv,yn,lev,her,t,y,x,s0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,N,un,uv,yn,cm,lev,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,N,re,un,uv,yn,cm,lev,gr,her,t,y,l]
    linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,N,re,un,uv,yn,cm,lev,gr,her,y,l,y2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,N,un,uv,yn,cm,lev,gr,her,t,y,z3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,N,uv,ue,yn,cm,lev,gr,her,j,y]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,N,un,uv,yn,cm,lev,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev; split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pole.1,hg,hs,K,uv,av,yn,lev,rv,lmu,xmu,t,y,s0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,hg,hs,K,ut,uv,yn,lev,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pole.1,hs,K,uv,av,yn,cm,lev,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,hg,hs,K,ut,uv,av,ay,lev,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,hs,K,re,av,yn,cm,lev,rv,lmu,xmu,g,t,y,s0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,hs,K,ut,uv,av,ay,cm,lev,rv,lmu,xmu,g,t,y,s0]
   ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pole.1,hs,hX,K,re,ut,yn,cm,lev,rv,g,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pole.1,hg,hs,K,uv,yn,lev,rv,y,s0]
   ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,hs,hL,K,ut,uv,yn,cm,lev,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.ha
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.so
  have S:=h.b0
  have U:=h.mains60
  have V:=h.q.hv.1
  have W:=h.q.hp
  have y0:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev; split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,t,l,x,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,t,x,y]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,t,l,y]
   ·rcases splitGap53 W (by decide) (13) with s0|s0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,y,s0]
    ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lm,la,t,y,s1]
     ·rcases splitGap53 W (by decide) (14) with s2|s2
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,t,y,s2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,t,y]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,ut,yn,lev,lm,la,t,y]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,K,ut,yn,lev,lm,t,y,s11]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,K,ut,yn,lev,lm,t,y,s11]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,t,l,x,y]
   ·rcases splitGap53 W (by decide) (10) with s0|s0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.w2,K,ut,yn,cm,lev,lm,la,g,t,x,y,s0]
    ·rcases step53 e 0 with s1|s1
     ·rcases splitGap53 W (by decide) (11) with s2|s2
      ·linarith only[h.q.hL,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.w2,K,ut,av,yn,cm,lev,lm,g,t,x,y,s1,s2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,t,x,y,s1]
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,av,yn,lev,lm,la,t,x,y]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.hi,high.eq,high.w2,K,ut,yn,lev,la,t,x,y,s23]
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,K,uv,ay,cm,g,t,l,y,s0]
    ·rcases step53 b 0 with s1|s1
     ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 W (by decide) (10) with s3|s3
       ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,high.w2,high.w5,K,ut,yn,cm,lev,g,t,l,y,s3]
       ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,K,ut,ay,cm,lev,la,g,t,l,y,s02,s2]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[h.q.hX,h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,high.w2,K,ut,ay,cm,lev,g,t,l,y,s02,s2,s21]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,K,ut,uv,ay,cm,lev,g,t,l,y,s02,s1]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hX,h.q.he.2,h.pay.pole.1,high.eq,high.w2,high.w5,K,ut,yn,cm,lev,lm,g,t,l,y,s1]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[h.q.hX,h.q.he.2,h.q.hi,h.pay.pole.1,high.eq,high.w2,high.w5,K,ut,ay,cm,lev,g,t,l,y,s1,s11]
    ·linarith only[h.q.hX,h.q.hi,h.pay.pole.1,high.src,high.eq,high.w2,K,ut,ay,cm,lev,lm,g,t,l,y,s01,s02]
    ·linarith only[h.q.hX,h.q.hi,h.pay.pole.1,high.src,high.eq,high.w2,K,ut,ay,cm,lev,lm,g,t,l,y,s01,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,K,un,uv,ay,cm,g,t,y7,s0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,K,ut,uv,ay,cm,lev,la,g,t,y7,s02]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,K,uv,ay,cm,lev,g,t,y7]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,K,ut,ay,cm,lev,g,t,y7,s02]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,K,ut,ay,cm,lev,g,t,y7,s02]
    ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,K,un,uv,ay,cm,g,y,ge8,s0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,K,ut,uv,ay,cm,lev,la,g,y,ge8,s02]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,K,uv,ay,cm,lev,g,y,ge8]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,K,ut,ay,cm,lev,g,y,ge8,s02]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,K,ut,ay,cm,lev,g,y,ge8,s02]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,K,av,yn,lev,lm,la,g,cg,y,s0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,K,ut,yn,lev,lm,la,g,cg,y,s0,s02]
   ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,K,uv,ay,g,cg,y,s0,s1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,K,ut,uv,ay,lev,la,g,cg,y,s0,s12]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,K,uv,ay,lev,g,cg,y,s0]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,K,ut,ay,lev,g,cg,y,s0,s12]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,K,ut,ay,lev,g,cg,y,s0,s12]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,K,av,yn,lev,lm,la,g,cg,y,s0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pole.1,high.w2,K,ut,yn,lev,g,cg,y,s0,s02]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.w2,K,re,ut,yn,lev,hw,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,high.eq,high.w2,K,re,av,yn,lev,la,hw,g,cg,y]
