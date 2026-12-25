import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rF64y60p0:Rules53 .f 64 ⟨1461612126,1418115826,-1331634534,342144218,757856022,-510587919,-115133494,0,251161218,0,20000000,235094868,-530314195,2120,27928572,0,13953401⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.he.1
  have K:=h.q.he.2
  have M:=h.oddLimit
  have N:=h.q.hi
  have Q:=h.q.hr
  have R:=h.bi
  have S:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,N,S,B,A,ue,yn,D,I,ezr,erz,kz,kwz,l,y,M]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,R,Q,J,B,ur,yn,D,I,F,erz,az,ar,t,y,M,s0x,s0x1]
   ·linarith only[lev,R,Q,J,B,A,ur,D,rb,I,F,ezr,erz,ar,t,y,s0x1]
   ·linarith only[lev,R,Q,J,B,A,ut,ur,D,I,F,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,R,J,B,A,ur,yn,D,rb,I,F,ezr,erz,ar,t,y,M,s0x3]
   ·linarith only[lev,R,Q,h.q.ha,J,B,A,ur,D,I,F,ezr,erz,az,t,y,s0x3]
   ·linarith only[lev,N,R,h.q.hv.2,A,un,ay,D,rb,I,F,ez,ezr,erz,t,y,M,s0x3]
   ·linarith only[lev,R,Q,J,B,A,ur,D,rb,I,F,ezr,erz,ar,t,y,s0x3]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,K,S,B,uv,av,uk,D,I,F,ezr,kz,kwz,low,y,s0x,s0x1]
   ·linarith only[lev,N,R,B,ut,uv,uk,D,I,F,ez,kz,kwz,low,y,s0x]
   ·linarith only[lev,N,K,S,B,A,ut,uv,D,I,F,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,N,K,S,B,A,ut,uv,D,I,F,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,N,K,S,B,A,ut,uv,D,I,F,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,N,K,S,B,A,ut,uv,D,I,F,kz,kwz,low,y,s0x1,s0x3]
   ·linarith only[lev,K,S,B,A,ut,uv,D,h.pay.floor,I,F,kz,kwz,low,y,s0x1,s0x3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.hc
  have F:=h.pay.pos
  have I:=h.q.hL
  have J:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,J,h.q.ha,h.q.he.2,h.so,F,A,uv,uk,ue,D,B,h.cz,I,hg,her,y,x]
   ·linarith only[lev,J,h.q.hv.2,h.q.he.2,h.so,F,A,uv,ue,D,h.cz,I,hg,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,h.q.hi,J,h.q.ha,h.so,F,A,uv,uk,D,cm,B,h.cz,I,gr,her,t,y]
   ·linarith only[lev,h.q.hi,J,h.q.ha,A,uv,uk,D,cm,B,h.cz,ef,gr,her,lf,a1,l,y]
   ·linarith only[lev,h.q.hi,J,A,ut,uv,av,D,cm,B,h.cz,I,ef,gr,her,lf,a1,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  have N:=h.pay.floor
  have Q:=h.q.hc
  have R:=h.q.ha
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
    ·linarith only[lev,F,K,R,D,I,B,A,av,ue,Q,N,J,hg,hs,lmu,t,y,s0x]
    ·linarith only[lev,K,D,I,B,A,uv,ue,Q,rb,J,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,K,R,D,I,B,A,av,ue,Q,N,J,hg,hs,t,l,y,s0x]
    ·linarith only[lev,K,R,D,I,B,A,uv,ue,Q,N,J,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,K,R,D,I,B,A,uv,av,ue,Q,J,hg,hs,lmu,t,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (15) with s1x|s1x
     ·rcases step53 b 0 with s2x|s2x
      ·rcases step53 w (21) with s3x|s3x
       ·linarith only[lev,K,h.q.hv.2,D,I,B,ut,uv,Q,J,hg,hk,lmu,t,y,s0x,s1x,s3x]
       ·linarith only[lev,K,h.q.hv.1,D,h.q.hs,I,B,um,ut,Q,J,hg,hs,lmu,t,y,s0x,s3x]
      ·linarith only[lev,h.bi,h.q.hv.2,D,I,B,A,ut,uv,Q,J,hg,hk,lmu,t,y,s0x,s2x]
     ·linarith only[lev,F,K,I,B,A,ut,uv,cm,J,ie,hk,lmu,l,y,g,s0x,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,F,K,I,B,A,ut,uv,uk,ue,cm,J,rv,l,y,g,s0x]
    ·have s0x6:1≤e:=by have:=F;omega
     have s0x7:=hv s0x
     linarith only[lev,F,K,D,I,B,A,uv,ue,cm,J,hk,rv,l,y,g,s0x7]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,K,R,D,I,B,A,uv,uk,ue,Q,cm,N,J,hs,hL,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,K,R,D,I,B,A,uv,ue,cm,N,J,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,K,D,I,B,A,uv,ue,cm,rb,J,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,K,D,I,B,A,uv,ue,rb,J,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,F,K,I,B,A,uv,uk,ue,J,hs,rv,y,s0x,s1x,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=F;omega
       have s3x7:=hv s3x
       linarith only[lev,F,K,D,I,B,A,uv,ue,J,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x7]
     ·linarith only[lev,K,D,I,B,A,uv,ue,cm,rb,J,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.pay.floor
  have F:=h.cz
  have I:=h.q.ha
  have J:=h.q.he.2
  have K:=h.q.hi
  have M:=h.q.hL
  have N:=h.bi
  have Q:=h.b0
  have R:=h.q.hc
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
   ·linarith only[lev,Q,B,A,ut,uv,av,ue,R,D,F,hg,high.eq,la,lb,y,t,l]
   ·linarith only[lev,Q,B,A,ut,uv,av,ue,R,D,F,M,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,Q,I,B,A,uv,av,ue,R,D,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,K,Q,I,J,B,ut,av,R,D,F,M,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,Q,I,J,B,A,uv,av,R,D,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,K,Q,I,J,B,A,ut,av,R,F,M,hg,high.eq,lm,la,y,t]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,Q,I,J,B,av,cm,F,high.w2,high.w5,lm,la,g,y,t,l,s0x,s0x1]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases step53 e 0 with s2x|s2x
      ·rcases splitGap53 S (by decide) (21) with s3x|s3x
       ·linarith only[lev,N,I,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x1,s0x3,s2x,s3x]
       ·linarith only[lev,K,N,ut,av,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s0x,s0x3,s1x,s3x]
      ·rcases splitGap53 S (by decide) (20) with s3x|s3x
       ·linarith only[lev,N,h.q.hv.2,I,ut,av,cm,F,high.w2,high.w5,g,y,t,l,s0x1,s0x2,s0x3,s3x]
       ·linarith only[lev,N,I,A,av,cm,F,high.eq,high.w2,g,y,t,l,s0x2,s0x3,s1x,s2x,s3x]
     ·have s1x6:1≤e:=by have:=K;omega
      linarith only[lev,N,ut,av,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s0x2,s0x3,s1x,s1x1,s1x6]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 S (by decide) (20) with s2x|s2x
      ·linarith only[lev,N,I,J,A,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x3,s2x]
      ·rcases step53 e 0 with s3x|s3x
       ·linarith only[lev,K,N,ut,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s0x1,s0x3,s1x,s3x]
       ·rcases step53 a (0) with s4x|s4x
        ·linarith only[lev,K,N,ut,av,cm,F,high.eq,lm,g,y,t,l,s0x3,s1x,s2x,s3x,s4x]
        ·rcases splitGap53 S (by decide) (21) with s5x|s5x
         ·linarith only[lev,N,J,ut,R,F,hg,high.eq,lm,y,t,l,s0x,s0x1,s0x3,s1x,s4x,s5x]
         ·linarith only[lev,K,N,J,ut,uv,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x3,s1x,s5x]
     ·have s1x6:1≤e:=by have:=K;omega
      linarith only[lev,K,N,J,ut,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s0x3,s1x,s1x1,s1x5]
    ·linarith only[lev,N,I,B,ut,av,cm,F,high.w2,high.w5,lm,la,g,y,t,l,s0x3,s0x4]
    ·linarith only[lev,N,I,B,ut,av,cm,F,high.w2,high.w5,lm,la,g,y,t,l,s0x3,s0x4]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,Q,J,B,A,ut,av,cm,D,F,M,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,Q,J,B,A,ut,av,cm,D,F,M,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,Q,I,B,A,uv,uk,ue,F,M,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,Q,I,B,A,uv,ue,D,F,M,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,Q,I,B,A,uv,uk,ue,cm,F,M,high.eq,high.w2,lm,la,lb,cg,y]
theorem rF64y60p1:Rules53 .f 64 ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  have K:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,D,J,A,un,B,I,ezr,erz,kz,kwz,t,l,y]
  ·linarith only[lev,D,J,h.q.he.1,A,un,uv,yn,B,I,F,ezr,erz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
    ·linarith only[lev,D,J,h.q.he.2,uv,B,I,F,ez,kz,kwz,low,y,s0x,s1x]
    ·linarith only[lev,J,h.q.he.2,uv,uk,B,I,F,ez,kz,kwz,low,y,s0x,s1x1]
   ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
    ·linarith only[lev,D,J,ut,uk,B,I,F,ez,kz,kwz,low,y,s0x,s1x]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·linarith only[lev,D,K,ut,uv,uk,B,I,F,ez,kz,y,s0x,s1x,s2x]
     ·linarith only[lev,D,J,ut,uv,uk,B,I,F,ez,kz,y,s0x,s1x,s2x1]
   ·linarith only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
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
    ·linarith only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,t,l,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (15) with s1x|s1x
     ·linarith only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,lmu,t,y,s0x,s1x]
     ·linarith only[lev,D,I,F,J,A,uv,cm,K,ie,hk,rv,lmu,t,y,s0x,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,I,F,J,A,uv,ue,cm,K,hk,rv,hL,l,y,g,s0x]
    ·have s0x6:1≤e:=by have:=D;omega
     have s0x7:=hv s0x
     linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,l,y,g,s0x7]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,D,I,Q,B,J,A,un,uv,N,cm,K,hs,rv,hL,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,I,F,B,J,A,un,uv,cm,K,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,K,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,I,F,J,A,uv,ue,K,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=D;omega
       have s3x7:=hv s3x
       linarith only[lev,D,I,B,J,A,uv,ue,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x7]
     ·linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.cz
  have F:=h.q.hi
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.q.hc
  have M:=h.bi
  have N:=h.so
  have Q:=h.q.hp
  have R:=h.b0
  have S:=h.vCases
  have U:=h.q.ha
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
   ·linarith only[lev,R,I,B,N,A,uv,K,D,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,R,I,B,N,A,uv,K,D,J,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,R,B,N,A,uv,ue,K,D,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,F,R,I,U,B,A,uv,av,K,D,J,hg,high.eq,la,y,t]
   ·linarith only[lev,F,R,B,N,A,un,uv,K,D,high.eq,hw,high.w2,la,y,t,l]
   ·rcases S with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·rcases splitGap53 Q (by decide) (21) with s1x|s1x
     ·linarith only[lev,R,I,B,A,ut,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x]
     ·rcases h.mains60 high with ⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3,s2x4⟩|⟨s2x,s2x1,s2x2,s2x3,s2x4⟩
      ·rcases h.uCases with s3x|⟨s3x0,s3x1,s3x2,s3x3,s3x4⟩
       ·rcases step53 e 0 with s4x|s4x
        ·linarith only[lev,R,N,av,K,D,J,hg,ie,high.eq,la,y,t,s0x,s1x,s2x,s4x]
        ·linarith only[lev,R,N,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x,s3x,s4x]
       ·linarith only[lev,F,B,N,uv,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x,s3x2]
      ·rcases step53 i 0 with s3x|s3x
       ·linarith only[lev,R,N,ut,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith only[lev,N,ut,av,K,cm,D,J,ie,high.eq,la,y,t,s0x,s1x,s2x,s3x]
      ·linarith only[lev,F,R,N,ut,av,K,D,J,high.eq,la,y,t,s0x,s1x,s2x,s2x2]
      ·linarith only[lev,F,R,N,ut,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x1]
      ·linarith only[lev,F,R,N,ut,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x1]
    ·have s0x6:1≤e:=by have:=F;omega
     rcases splitGap53 Q (by decide) (22) with s1x|s1x
     ·linarith only[lev,R,I,B,A,uv,K,D,J,hg,high.eq,la,y,t,s0x1,s0x3,s1x]
     ·linarith only[lev,F,M,I,N,A,uv,cm,D,J,ie,high.eq,g,y,t,s0x1,s1x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith only[lev,F,M,B,uv,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·rcases splitGap53 Q (by decide) (20) with s2x|s2x
      ·linarith only[lev,M,I,B,uv,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x,s2x]
      ·rcases step53 e 0 with s3x|s3x
       ·rcases splitGap53 Q (by decide) (21) with s4x|s4x
        ·linarith only[lev,M,av,cm,D,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s3x,s4x]
        ·linarith only[lev,F,M,av,cm,D,ie,high.eq,high.w5,lm,g,y,t,l,s0x,s1x1,s4x]
       ·rcases h.uCases with s4x|⟨s4x0,s4x1,s4x2,s4x3,s4x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with s5x|s5x
         ·linarith only[lev,M,B,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1,s4x,s5x]
         ·rcases step53 a (0) with s6x|s6x
          ·linarith only[lev,F,M,cm,D,high.eq,lm,g,y,t,l,s1x1,s2x,s3x,s4x,s5x,s6x]
          ·linarith only[lev,M,cm,D,ie,high.eq,lm,g,y,t,l,s1x1,s2x,s3x,s4x,s5x,s6x]
        ·rcases splitGap53 Q (by decide) (21) with s5x|s5x
         ·linarith only[lev,M,I,B,uv,cm,D,high.w5,lm,g,y,t,l,s0x,s1x1,s4x2,s5x]
         ·linarith only[lev,M,uv,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1,s3x,s4x2,s5x]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases step53 e 0 with s2x|s2x
      ·rcases splitGap53 Q (by decide) (21) with s3x|s3x
       ·linarith only[lev,M,U,ut,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x1,s2x,s3x]
       ·linarith only[lev,F,M,ut,cm,D,high.eq,high.w2,high.w5,g,y,t,l,s0x,s0x1,s1x,s3x]
      ·rcases splitGap53 Q (by decide) (20) with s3x|s3x
       ·linarith only[lev,M,I,U,A,av,cm,D,high.eq,high.w2,g,y,t,l,s0x2,s1x,s3x]
       ·linarith only[lev,M,ut,av,cm,D,ie,high.eq,g,y,t,l,s0x,s0x2,s1x,s2x,s3x]
     ·have s1x6:1≤e:=by have:=F;omega
      rcases splitGap53 Q (by decide) (21) with s2x|s2x
      ·linarith only[lev,M,B,ut,av,cm,D,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x5,s2x]
      ·linarith only[lev,F,M,A,un,uv,cm,D,ie,high.eq,high.w2,g,y,t,l,s1x1,s2x]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 Q (by decide) (20) with s2x|s2x
      ·linarith only[lev,M,I,U,B,ut,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s2x]
      ·rcases step53 e 0 with s3x|s3x
       ·linarith only[lev,F,M,ut,cm,D,high.w2,high.w5,g,y,t,l,s0x,s0x1,s1x,s3x]
       ·rcases step53 a (0) with s4x|s4x
        ·linarith only[lev,F,M,ut,av,cm,D,high.eq,lm,g,y,t,l,s1x,s2x,s3x,s4x]
        ·rcases splitGap53 Q (by decide) (21) with s5x|s5x
         ·linarith only[lev,M,B,ut,K,D,hg,high.eq,lm,y,t,l,s0x,s0x1,s1x,s4x,s5x]
         ·linarith only[lev,F,M,ut,cm,D,high.w2,high.w5,g,y,t,l,s0x,s1x,s3x,s5x]
     ·have s1x6:1≤e:=by have:=F;omega
      linarith only[lev,F,M,B,ut,cm,D,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,M,I,ut,cm,D,ie,high.eq,high.w2,lm,g,y,t,l,s0x,s0x1,s1x]
     ·have s1x6:1≤e:=by have:=F;omega
      linarith only[lev,M,I,ut,cm,D,high.eq,high.w2,g,y,t,l,s0x1,s0x2,s1x,s1x1,s1x5]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,M,I,ut,cm,D,ie,high.eq,high.w2,lm,g,y,t,l,s0x,s0x1,s1x]
     ·have s1x6:1≤e:=by have:=F;omega
      linarith only[lev,M,I,ut,cm,D,high.eq,high.w2,g,y,t,l,s0x1,s0x2,s1x,s1x1,s1x5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,F,M,B,N,A,uv,cm,D,J,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,F,M,B,N,A,uv,cm,D,J,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,R,I,B,N,A,uv,ue,D,J,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,R,I,B,N,A,uv,ue,D,J,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,R,B,re,N,A,uv,ue,K,D,J,high.eq,hw,high.w2,la,cg,y]
