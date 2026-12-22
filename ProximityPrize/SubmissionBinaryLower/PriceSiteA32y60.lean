import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rA32y60p0:Rules53 .a 32 ⟨2018191917,1934626650,-1816604943,584904344,915724810,-840826601,-11415853,0,576256843,178978884,27284163,350017071,-869620022,276605405,44528483,0,46100548⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.oddLimit
  have J:=h.q.hi
  have K:=h.cz
  have M:=h.q.he.1
  have N:=h.bi
  have Q:=h.so
  have R:=h.zeros60
  have S:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,J,Q,B,A,ue,yn,D,K,ezr,erz,kz,kwz,l,y,I]
  ·linarith only[lev,J,N,B,A,ue,yn,D,rb,ezr,erz,kz,kwz,l,qz,y,I]
  ·rcases R with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,N,M,B,ur,yn,D,rb,K,F,erz,az,ar,t,y,I,s0x,s0x1]
   ·linarith only[lev,N,M,B,A,ur,yn,D,rb,K,F,ezr,erz,ar,t,y,I,s0x1]
   ·linarith only[lev,N,h.q.hr,M,B,A,ut,ur,D,K,F,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,N,M,A,ur,yn,ay,D,rb,K,F,ezr,erz,ar,t,y,I,s0x3]
   ·linarith only[lev,N,h.q.hr,M,B,A,ur,yn,D,K,F,ezr,erz,az,t,y,I,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,N,h.q.hv.2,B,A,un,D,rb,K,F,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,N,M,B,ur,yn,D,rb,K,F,erz,az,ar,t,y,I,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·rcases step53 w (-1) with s4x|s4x
       ·linarith only[lev,N,h.q.hr,M,A,ur,yn,D,K,F,ezr,erz,t,y,I,s0x3,s1x,s4x]
       ·linarith only[lev,J,N,A,ut,D,K,F,ezr,ar,t,y,s0x3,s1x,s2x,s3x,s4x]
      ·linarith only[lev,N,re,B,A,ue,D,K,F,ezr,erz,ar,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[lev,N,M,B,A,ut,uv,ur,D,K,F,erz,az,t,y,s1x,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,N,h.q.hv.2,M,A,un,D,rb,K,F,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,N,M,B,ur,yn,D,rb,K,F,erz,az,ar,t,y,I,s1x,s1x1]
    ·linarith only[lev,J,N,M,A,un,yn,D,K,F,ezr,erz,ar,t,y,I,s0x3,s1x]
  ·linarith only[lev,Q,B,A,ur,ue,yn,D,rb,F,ezr,erz,kz,t,qz,y,I]
  ·linarith only[lev,N,M,Q,B,A,ur,yn,D,rb,K,F,ezr,erz,t,y,I]
  ·rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[lev,J,S,Q,B,ut,uk,D,K,F,ez,kz,kwz,t,y,s0x]
   ·rcases h.neg hz with s1x|⟨s1x,s1x1⟩
    ·rcases R with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[lev,J,Q,B,av,uk,ue,D,K,F,kz,kwz,az,t,y,s0x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,J,N,B,ut,uv,uk,D,K,F,kz,t,y,s0x,s1x,s3x]
      ·obtain ⟨s3x6,s3x7,s3x8,_⟩:=hz.hv s3x
       linarith only[lev,J,N,B,ut,uv,D,K,F,kz,t,y,s0x,s1x,s3x5,s3x6]
     ·linarith only[lev,J,Q,B,A,ut,uv,D,K,F,kz,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,J,N,B,A,ut,uv,D,K,F,kz,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,J,N,B,A,ut,uv,D,K,F,kz,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,J,Q,B,A,ut,uv,D,K,F,kz,t,y,s0x,s1x,s2x1,s2x3]
     ·linarith only[lev,J,Q,B,A,ut,uv,D,K,F,kz,kwz,t,y,s0x,s2x1,s2x3]
    ·rcases R with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[lev,J,Q,B,av,uk,ue,D,K,F,kz,kwz,az,t,y,s0x,s2x1]
     ·linarith only[lev,J,N,B,ut,D,K,F,ez,kz,t,y,s0x,s1x,s1x1,s2x]
     ·linarith only[lev,J,N,B,A,ut,uv,D,K,F,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,J,N,B,A,ut,uv,D,K,F,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,J,N,B,A,ut,uv,D,K,F,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,J,N,B,A,ut,uv,D,K,F,kz,t,y,s0x,s1x1,s2x1,s2x3]
     ·linarith only[lev,J,Q,B,A,ut,uv,D,K,F,kz,kwz,t,y,s0x,s2x1,s2x3]
  ·linarith only[lev,J,h.q.ha,S,Q,B,A,ue,D,h.pay.floor,F,ezr,kz,kwz,t,qz,y]
  ·linarith only[lev,S,Q,B,A,uv,av,uk,ue,D,h.pay.floor,K,F,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.ha
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,N,h.q.hv.2,h.q.hK,F,K,h.so,A,uv,I,cm,B,Q,J,her,lf,y,s0x]
   ·linarith only[lev,M,N,F,K,h.so,D,A,uv,av,I,cm,Q,J,her,t,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,N,F,D,A,uv,ue,I,cm,B,Q,J,ef,her,lf,t,y,s0x]
   ·linarith only[lev,M,N,F,K,h.so,D,A,uv,av,I,cm,Q,J,her,j,y,s0x]
  ·linarith only[lev,M,N,F,h.so,D,A,uv,I,cm,B,Q,ef,gr,her,t,l,y]
  ·linarith only[lev,M,N,F,A,uv,av,I,cm,B,Q,J,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hi
  have J:=h.b0
  have K:=h.q.ha
  have N:=h.so
  have Q:=h.cz
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=I;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,J,K,D,N,B,A,uv,av,ue,R,Q,hg,hs,lmu,t,y,s0x]
    ·linarith only[lev,J,K,D,N,B,A,uv,ue,R,F,Q,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,J,K,D,N,B,A,uv,av,ue,R,Q,hg,hs,t,l,y,s0x]
    ·linarith only[lev,J,K,D,N,B,A,uv,ue,R,F,Q,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,J,K,D,N,B,A,uv,ue,R,cm,F,Q,hs,lmu,t,y,s0x]
    ·linarith only[lev,J,K,D,N,B,A,uv,ue,R,F,Q,hg,hk,rv,lmu,t,y,s0x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,I,J,N,B,A,uk,ue,cm,rb,Q,hk,rv,l,y,g,s0x]
    ·have s0x6:1≤e:=by have:=I;omega
     have s0x7:=hv s0x
     linarith only[lev,I,J,D,N,B,A,uv,ue,cm,Q,hk,rv,l,y,g,s0x7]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,J,K,D,N,B,A,uv,av,ue,R,cm,F,Q,hs,hL,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,J,K,D,N,B,A,uv,ue,cm,F,Q,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,J,K,D,N,B,A,uv,ue,cm,F,Q,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,J,D,N,B,A,uv,ue,rb,Q,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,I,J,N,B,A,uk,ue,rb,Q,hk,rv,y,s0x,s1x,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=I;omega
       have s3x7:=hv s3x
       linarith only[lev,I,J,D,N,B,A,uv,ue,Q,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x7]
     ·linarith only[lev,J,D,N,B,A,uv,ue,cm,rb,Q,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hc
  have J:=h.pay.floor
  have K:=h.q.hL
  have M:=h.q.he.2
  have N:=h.q.ha
  have Q:=h.b0
  have R:=h.bi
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
   ·linarith only[lev,Q,N,M,A,B,ut,av,ue,I,J,F,hg,high.eq,la,y,t,l]
   ·linarith only[lev,Q,N,M,A,B,ut,av,ue,I,J,F,K,hg,high.eq,la,y,t]
   ·linarith only[lev,Q,N,M,A,B,ut,av,ue,I,J,F,hg,high.eq,la,y,t,l]
   ·linarith only[lev,Q,N,M,A,B,uv,av,ue,I,J,F,K,hg,high.eq,lm,la,y]
   ·linarith only[lev,Q,N,A,B,uv,av,ue,I,cm,J,F,high.eq,lm,la,lb,y,l]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,D,Q,h.q.hv.1,N,M,A,ut,av,I,F,K,hg,high.eq,la,y,t,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·linarith only[lev,D,Q,N,A,B,ut,av,I,F,K,hg,high.eq,la,y,t,s0x,s1x]
     ·rcases S with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,D,Q,h.so,A,uv,av,I,cm,F,K,high.eq,lm,la,y,t,s0x,s3x]
       ·linarith only[lev,D,Q,A,ut,av,I,cm,F,K,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith only[lev,D,Q,h.so,A,ut,av,I,F,K,high.eq,la,y,t,s0x,s1x,s2x,s3x2]
       ·linarith only[lev,D,Q,h.so,A,ut,av,I,F,K,high.eq,high.w2,la,y,t,s0x,s1x,s3x1]
       ·linarith only[lev,D,Q,h.so,A,ut,av,I,F,K,high.eq,high.w2,la,y,t,s0x,s1x,s3x1]
      ·have s2x6:1≤e:=by have:=D;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[lev,D,Q,M,A,ut,av,I,F,K,hg,high.eq,la,y,t,s2x1,s2x3,s3x]
       ·linarith only[lev,D,Q,A,B,ut,uv,I,cm,F,K,high.eq,high.w2,lm,la,y,s2x1,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,D,Q,N,A,av,cm,F,high.w2,high.w5,lm,la,g,y,t,l,s0x,s0x1]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,D,R,N,B,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s0x2,s0x3,s1x]
     ·have s1x6:1≤e:=by have:=D;omega
      linarith only[lev,D,R,ut,av,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s0x2,s0x3,s1x1,s1x6]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases step53 i 0 with s2x|s2x
      ·rcases splitGap53 h.q.hp (by decide) (10) with s3x|s3x
       ·linarith only[lev,R,N,M,B,av,cm,F,high.eq,high.w2,high.w5,lm,y,t,l,s0x3,s2x,s3x]
       ·linarith only[lev,D,R,A,ut,av,cm,J,F,high.w5,lm,g,y,t,l,s0x3,s1x,s3x]
      ·linarith only[lev,R,M,ut,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s0x1,s0x3,s1x,s2x]
     ·have s1x6:1≤e:=by have:=D;omega
      linarith only[lev,D,R,M,ut,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x3,s1x,s1x1,s1x5]
    ·linarith only[lev,R,N,A,ut,av,cm,F,high.w2,high.w5,lm,la,g,y,t,l,s0x3,s0x4]
    ·linarith only[lev,D,R,N,A,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x3,s0x4]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,Q,M,A,B,ut,av,cm,J,F,K,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,Q,M,A,B,ut,av,I,cm,J,F,K,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,Q,h.so,A,B,uv,uk,ue,F,K,high.eq,hw,high.w2,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,Q,N,A,B,uv,uk,ue,F,K,high.eq,hw,high.w2,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,Q,N,A,B,uv,uk,ue,I,cm,F,K,high.eq,high.w2,la,lb,cg,y]
theorem rA32y60p1:Rules53 .a 32 ⟨2028387084,1931226457,-1813388234,614096333,883885820,-1104568521,-47945747,0,483473187,168663601,27236035,324832434,-821935175,236055725,45493086,16610315,39342268⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hi
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.oddLimit
  have N:=h.bi
  have Q:=h.so
  have R:=h.q.he.2
  have S:=h.zeros60
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,I,N,Q,B,A,ue,D,J,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,I,N,h.q.ha,B,A,ue,D,h.pay.floor,ezr,erz,kz,kwz,t,l,x,qz,y]
  ·rcases S with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,N,B,ur,ue,yn,D,rb,J,F,K,erz,az,ar,t,y,M,s0x,s0x1]
   ·linarith only[lev,N,B,A,ur,ue,yn,D,rb,J,F,K,ezr,erz,ar,t,y,M,s0x1]
   ·linarith only[lev,N,h.q.hr,B,A,ut,ur,ue,D,J,F,K,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,N,re,A,ue,yn,ay,D,rb,J,F,K,ezr,erz,ar,t,y,M,s0x3]
   ·linarith only[lev,N,h.q.hr,B,A,ut,ur,ue,D,J,F,K,ezr,erz,az,t,y,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,N,h.q.hv.2,B,A,un,D,J,F,K,ez,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,N,B,ur,ue,yn,D,rb,J,F,K,erz,az,ar,t,y,M,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·rcases step53 w (-1) with s4x|s4x
       ·linarith only[lev,N,h.q.hr,A,ur,ue,yn,D,J,F,K,ezr,erz,t,y,M,s0x3,s1x,s4x]
       ·linarith only[lev,I,N,A,ut,D,J,F,K,ezr,ar,t,y,s0x3,s1x,s2x,s3x,s4x]
      ·linarith only[lev,N,h.q.hv.1,re,ut,ue,D,J,F,K,ezr,erz,ar,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[lev,N,B,ut,ur,ue,D,J,F,K,erz,az,t,y,s0x3,s1x,s2x7,s2x8]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,N,re,A,un,D,rb,J,F,K,ez,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,N,B,ur,ue,yn,D,rb,J,F,K,erz,az,ar,t,y,M,s1x,s1x1]
    ·linarith only[lev,I,N,re,A,un,yn,D,J,F,K,ezr,erz,ar,t,y,M,s0x3,s1x]
  ·linarith only[lev,Q,B,A,uv,ur,ue,D,rb,F,K,ezr,erz,kz,t,qz,y]
  ·linarith only[lev,N,Q,B,A,ur,ue,yn,D,rb,J,F,K,ezr,erz,t,y,M]
  ·rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[lev,I,R,Q,B,ut,uk,D,J,F,ez,kz,kwz,t,x,y,s0x]
   ·rcases h.neg hz with s1x|⟨s1x,s1x1⟩
    ·rcases S with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[lev,I,h.b0,Q,B,av,uk,D,J,F,ez,kz,t,x,y,s0x,s2x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,I,h.b0,R,Q,B,ut,uk,D,J,F,t,x,y,s0x,s2x,s3x]
      ·obtain ⟨s3x6,s3x7,s3x8,_⟩:=hz.hv s3x
       linarith only[lev,I,N,B,ut,uv,D,J,F,kz,t,x,y,s0x,s1x,s3x5,s3x6]
     ·linarith only[lev,I,Q,B,A,ut,uv,D,J,F,ez,kz,t,x,y,s0x,s2x1,s2x2]
     ·linarith only[lev,I,Q,B,A,ut,uv,D,J,F,ez,kz,t,x,y,s0x,s2x1,s2x2]
     ·linarith only[lev,I,Q,B,A,ut,uv,D,J,F,ez,kz,t,x,y,s0x,s2x1,s2x2]
     ·linarith only[lev,I,Q,B,A,ut,uv,D,J,F,ez,kz,t,x,y,s0x,s2x1,s2x3]
     ·linarith only[lev,I,h.b0,Q,B,A,ut,uv,D,J,F,ez,kz,x,y,s0x,s2x1,s2x3]
    ·rcases S with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[lev,I,h.b0,R,Q,B,av,uk,D,J,F,kz,x,y,s0x,s1x,s2x,s2x1]
     ·linarith only[lev,I,N,B,ut,D,J,F,ez,kz,t,x,y,s0x,s1x,s1x1,s2x]
     ·linarith only[lev,I,Q,B,A,ut,uv,D,J,F,ez,kz,t,x,y,s0x,s2x1,s2x2]
     ·linarith only[lev,I,Q,B,A,ut,uv,D,J,F,ez,kz,t,x,y,s0x,s2x1,s2x2]
     ·linarith only[lev,I,Q,B,A,ut,uv,D,J,F,ez,kz,t,x,y,s0x,s2x1,s2x2]
     ·linarith only[lev,I,Q,B,A,ut,uv,D,J,F,ez,kz,t,x,y,s0x,s2x1,s2x3]
     ·linarith only[lev,I,h.b0,Q,B,A,ut,uv,D,J,F,ez,kz,x,y,s0x,s2x1,s2x3]
  ·linarith only[lev,I,R,Q,B,A,uk,ue,D,F,K,ezr,kz,kwz,t,qz,y]
  ·linarith only[lev,R,Q,B,A,uv,av,uk,ue,D,h.pay.floor,J,F,K,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.pay.pos
  have I:=h.q.ha
  have J:=h.q.hX
  have K:=h.q.hL
  have M:=h.q.hc
  have N:=h.q.hi
  have Q:=h.b0
  have R:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,Q,h.q.hv.2,h.q.hK,I,D,h.so,A,uv,M,cm,B,R,K,J,her,lf,y,s0x]
   ·linarith only[lev,N,Q,I,D,h.so,F,A,uv,av,M,cm,R,K,J,her,t,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,Q,I,F,A,uv,ue,M,cm,B,R,K,J,ef,her,lf,t,y,s0x]
   ·linarith only[lev,N,Q,I,D,h.so,F,A,uv,av,M,cm,R,K,J,her,j,y,s0x]
  ·linarith only[lev,N,Q,I,D,h.so,F,A,uv,cm,B,R,J,ef,gr,her,t,l,y]
  ·linarith only[lev,N,Q,I,D,A,uv,ue,cm,B,R,K,J,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hi
  have J:=h.b0
  have K:=h.q.ha
  have N:=h.so
  have Q:=h.cz
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=I;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,J,K,D,N,B,A,av,uk,ue,R,Q,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,J,K,D,N,B,A,uv,ue,R,F,Q,hg,hk,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,J,K,D,N,B,A,uv,av,ue,R,Q,hg,hs,xmu,t,l,y,s0x]
    ·linarith only[lev,J,K,D,N,B,A,uv,ue,R,F,Q,hg,hk,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,J,K,D,N,B,A,uv,ue,R,cm,F,Q,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,J,K,D,N,B,A,uv,ue,R,F,Q,hg,hk,rv,lmu,xmu,t,y,s0x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,I,J,re,N,B,A,ue,cm,rb,Q,hk,rv,l,x,y,g,s0x]
    ·have s0x6:1≤e:=by have:=I;omega
     have s0x7:=hv s0x
     linarith only[lev,I,J,D,N,B,A,ut,ue,cm,Q,hk,rv,l,x,y,g,s0x7]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,J,K,D,N,B,A,uv,av,ue,cm,F,Q,hs,hL,hX,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,J,K,D,N,B,A,uv,ue,cm,F,Q,hk,rv,lmu,xmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,J,K,D,N,B,A,uv,ue,cm,F,Q,hk,rv,xmu,g,y,s0x,s1x,s2x]
     ·linarith only[lev,J,D,N,B,A,uv,ue,rb,Q,hk,rv,hL,hX,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,I,J,D,N,B,A,un,ue,Q,hk,xmu,y,s0x,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=I;omega
       have s3x7:=hv s3x
       linarith only[lev,I,J,D,N,B,A,ut,ue,Q,hk,rv,xmu,y,s1x,s1x1,s2x,s2x1,s3x7]
     ·linarith only[lev,J,D,N,B,A,uv,ue,cm,rb,Q,hk,rv,hL,hX,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.pay.pole.1
  have F:=h.pay.floor
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.q.hc
  have M:=h.q.hi
  have N:=h.q.hX
  have Q:=h.b0
  have R:=h.q.ha
  have S:=h.bi
  have U:=h.so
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
   ·linarith only[lev,Q,R,B,A,D,ut,av,ue,K,F,I,hg,high.eq,la,y,t,l,x]
   ·linarith only[lev,Q,R,B,A,D,ut,av,ue,K,F,I,J,hg,high.eq,la,y,t,x]
   ·linarith only[lev,M,Q,R,B,A,ut,av,K,F,I,N,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,Q,R,B,A,D,uv,av,ue,K,F,I,J,N,hg,high.eq,lm,la,y]
   ·linarith only[lev,Q,R,B,A,D,uv,av,ue,K,cm,F,I,high.eq,lm,la,y,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,M,Q,h.q.hv.1,R,B,A,ut,av,K,I,J,hg,high.eq,la,y,t,x,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·linarith only[lev,M,Q,A,D,ut,av,K,I,J,hg,high.eq,high.w2,la,y,t,x,s0x,s1x]
     ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,M,Q,B,U,A,ut,uv,av,K,cm,I,J,high.eq,la,y,x,s0x,s3x]
       ·linarith only[lev,M,Q,B,A,ut,K,cm,I,J,high.eq,la,y,t,x,s0x,s2x,s3x,s3x2]
       ·linarith only[lev,M,Q,B,A,ut,av,K,cm,I,J,high.eq,la,y,t,x,s0x,s2x,s3x]
       ·linarith only[lev,M,Q,U,A,ut,av,K,I,J,high.eq,lm,la,y,t,x,s0x,s3x1,s3x3]
       ·linarith only[lev,M,Q,U,A,ut,av,K,I,J,high.eq,lm,la,y,t,x,s0x,s3x1,s3x3]
      ·have s2x6:1≤e:=by have:=M;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[lev,M,Q,B,A,ut,av,K,I,J,hg,high.eq,la,y,t,x,s2x1,s2x3,s3x]
       ·linarith only[lev,M,Q,B,A,D,ut,uv,K,cm,F,I,J,high.eq,lm,la,y,x,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,Q,R,B,A,av,cm,I,N,high.w2,high.w5,lm,la,g,y,t,l,s0x,s0x1]
    ·linarith only[lev,S,R,ut,av,cm,I,N,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x1,s0x2,s0x3]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases step53 i 0 with s2x|s2x
      ·rcases splitGap53 h.q.hp (by decide) (10) with s3x|s3x
       ·linarith only[lev,S,R,B,D,av,cm,I,N,high.w2,high.w5,lm,g,y,t,l,s0x3,s2x,s3x]
       ·linarith only[lev,M,S,B,ut,cm,F,I,N,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s3x]
      ·linarith only[lev,S,B,ut,cm,I,N,high.w2,high.w5,lm,g,y,t,l,s0x,s0x1,s0x3,s1x,s2x]
     ·have s1x6:1≤e:=by have:=M;omega
      linarith only[lev,M,S,B,ut,cm,I,N,high.eq,high.w2,high.w5,g,y,t,l,s0x3,s1x,s1x1,s1x5]
    ·linarith only[lev,S,R,A,ut,av,cm,I,N,high.w2,high.w5,lm,la,g,y,t,l,s0x3,s0x4]
    ·linarith only[lev,M,S,R,A,ut,av,cm,I,N,high.w2,high.w5,lm,la,g,y,t,l,s0x3]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,Q,B,A,D,ut,av,cm,F,I,J,N,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,Q,B,A,D,ut,av,K,cm,F,I,J,N,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,Q,B,U,A,D,uv,ue,F,I,J,N,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,Q,B,U,A,D,uv,ue,F,I,J,N,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,Q,B,U,A,D,uv,ue,cm,F,I,J,N,high.eq,hw,high.w2,la,cg,y]
theorem rA32y60p2:Rules53 .a 32 ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.oddLimit
  have M:=h.q.he.1
  have N:=h.q.hv.2
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,D,I,M,A,un,yn,B,J,ezr,erz,kz,l,y,K]
  ·linarith only[lev,D,I,N,M,A,un,yn,B,ezr,kz,t,l,qz,y,K]
  ·linarith only[lev,D,I,M,A,un,yn,B,J,F,ezr,erz,kz,t,y,K]
  ·linarith only[lev,D,I,M,A,un,yn,B,F,ezr,erz,kz,t,qz,y,K]
  ·linarith only[lev,I,N,M,A,un,uv,yn,B,J,F,erz,kz,t,y,K]
  ·rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[lev,D,I,ut,uv,av,uk,ay,B,J,F,ez,kz,kwz,t,y,s0x]
   ·rcases h.neg hz with s1x|⟨s1x,s1x1⟩
    ·rcases h.zeros60 with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[lev,D,I,Q,uv,av,yn,ay,B,J,F,ez,t,y,s0x,s1x,s2x]
     ·linarith only[lev,D,Q,ut,uv,av,ay,B,J,F,ez,kz,t,y,s0x,s1x,s2x]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
     ·linarith only[lev,D,I,Q,A,uv,ay,B,J,F,ez,t,y,s0x,s1x,s2x1,s2x2]
    ·rcases h.zeros60 with ⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩
     ·linarith only[lev,D,I,uv,av,ay,B,J,F,ez,kz,t,y,s0x,s1x,s1x1,s2x]
     ·rcases splitGap53 h.q.hp (by decide) (4) with s3x|s3x
      ·linarith only[lev,D,I,ut,av,ay,B,J,F,ez,kz,t,y,s1x,s1x1,s2x,s3x]
      ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,erz,kz,t,y,s1x1,s3x]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
     ·linarith only[lev,D,I,A,uv,yn,B,J,F,ez,kz,t,y,s0x,s1x1,s2x1,s2x2]
  ·linarith only[lev,D,I,A,un,uv,yn,B,F,ezr,kz,kwz,t,qz,y,K]
  ·linarith only[lev,D,I,N,A,uv,yn,B,J,F,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.q.hi
  have J:=h.q.hc
  have K:=h.bi
  have M:=h.so
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,K,D,h.q.hK,h.q.he.2,M,A,un,uv,yn,J,cm,N,F,her,y,s0x]
   ·linarith only[lev,I,K,h.q.ha,M,A,un,uv,yn,J,cm,N,F,her,t,y,B,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,I,K,D,M,A,uv,yn,J,cm,N,F,her,t,y,B,s0x]
   ·linarith only[lev,I,K,D,h.q.ha,M,A,uv,yn,J,cm,N,F,her,j,y,B,s0x]
  ·linarith only[lev,I,K,M,A,un,uv,yn,cm,N,ie,gr,her,t,l,y,B]
  ·linarith only[lev,I,K,D,M,A,uv,yn,cm,N,F,ie,gr,her,t,y,B]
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
    ·linarith only[lev,I,F,Q,B,J,A,un,uv,yn,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,F,Q,B,J,A,un,uv,yn,N,K,hg,hs,rv,t,l,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,I,Q,B,J,A,uv,ue,yn,N,cm,K,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,I,re,J,ut,av,ue,yn,ay,cm,K,ie,hk,rv,l,y,g,s0x]
    ·have s0x6:1≤e:=by have:=D;omega
     have s0x7:=hv s0x
     rcases splitGap53 h.q.hp (by decide) (0) with s1x|s1x
     ·linarith only[lev,D,I,B,J,ut,uv,yn,cm,K,hk,rv,l,y,g,s0x7,s1x]
     ·linarith only[lev,D,I,F,B,J,A,uv,yn,cm,K,hk,rv,l,y,g,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,D,I,Q,B,J,A,uv,yn,N,cm,K,hs,rv,hL,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,D,I,F,B,J,A,uv,yn,cm,K,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,D,I,B,J,A,uv,ue,yn,cm,K,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,yn,K,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,I,F,re,J,ut,ue,yn,K,ie,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=D;omega
       have s3x7:=hv s3x
       rcases splitGap53 h.q.hp (by decide) (0) with s4x|s4x
       ·linarith only[lev,D,I,B,J,ut,uv,yn,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x7,s4x]
       ·linarith only[lev,D,I,F,B,J,A,uv,yn,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,yn,cm,K,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.q.hc
  have K:=h.q.hi
  have M:=h.b0
  have N:=h.so
  have Q:=h.bi
  have R:=h.q.ha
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
   ·linarith only[lev,M,D,R,B,re,A,uv,yn,J,F,hg,high.eq,high.w2,la,y,t,l]
   ·linarith only[lev,M,D,R,B,A,uv,av,yn,J,F,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,M,D,R,B,A,uv,av,yn,J,F,hg,high.eq,high.w2,la,y,t,l]
   ·linarith only[lev,M,D,R,B,A,uv,av,yn,J,F,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,B,re,N,A,uv,ue,ay,J,cm,F,high.eq,hw,high.w2,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,M,D,R,B,N,ut,av,yn,J,F,I,hg,high.eq,la,y,t,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·linarith only[lev,K,M,N,A,uv,av,yn,J,F,I,hg,ie,high.eq,la,y,t,s0x,s1x]
     ·rcases S with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,K,Q,B,N,uv,av,ay,J,F,I,high.eq,la,y,t,s0x,s2x,s3x]
       ·linarith only[lev,M,N,ut,av,yn,J,cm,F,I,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith only[lev,K,M,N,ut,av,yn,J,F,I,high.eq,la,y,t,s0x,s2x,s3x,s3x2]
       ·linarith only[lev,K,N,ut,av,yn,J,F,I,high.eq,high.w2,la,y,t,s0x,s2x,s3x1,s3x2]
       ·linarith only[lev,K,N,ut,av,yn,J,F,I,high.eq,high.w2,la,y,t,s0x,s2x,s3x1,s3x2]
      ·have s2x6:1≤e:=by have:=K;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[lev,M,D,B,A,uv,yn,J,F,I,hg,high.eq,la,y,t,s2x1,s2x3,s3x]
       ·linarith only[lev,K,Q,N,A,un,uv,ay,cm,F,I,ie,high.eq,la,g,y,t,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith only[lev,K,Q,B,uv,av,ay,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·linarith only[lev,Q,D,B,uv,av,ay,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,Q,D,A,ut,av,yn,cm,F,high.eq,high.w2,la,g,y,t,l,s0x2,s1x]
     ·have s1x6:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,ut,ay,cm,F,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,Q,B,ut,av,yn,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·have s1x6:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,ut,ay,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5]
    ·linarith only[lev,Q,D,ut,yn,ay,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
    ·linarith only[lev,Q,D,ut,yn,ay,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,Q,B,A,ut,uv,av,yn,cm,F,I,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,Q,R,B,A,uv,yn,J,cm,F,I,high.eq,high.w2,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,M,D,B,N,A,uv,ue,ay,F,I,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,M,D,B,N,A,uv,ue,ay,F,I,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,M,D,B,re,N,A,uv,ay,J,F,I,high.eq,hw,high.w2,la,cg,y]
