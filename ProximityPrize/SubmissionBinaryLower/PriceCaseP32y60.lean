import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rP32y60p0:Rules53 .p 32 ⟨2133898588,1896037278,-1780097976,501017068,969570819,-890661866,-424659799,0,131395609,1744129015,26737958,272458410,-463987283,48412671,30984022,10584980,51383063⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.he.1
  have K:=h.oddLimit
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hr
  have R:=h.pay.floor
  have S:=h.q.hi
  have U:=h.so
  have V:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,S,N,U,B,A,ue,yn,D,M,ezr,erz,kwz,l,x,y,K]
  ·linarith only[lev,h.q.ha,U,B,A,ue,D,cm,R,rb,ezr,erz,kz,kwz,l,x,qz,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,N,Q,J,B,ur,yn,D,M,F,I,erz,az,ar,t,y,K,s0x,s0x1]
   ·linarith only[lev,N,B,A,ur,ue,yn,D,rb,M,F,I,ezr,erz,ar,t,y,K,s0x1]
   ·linarith only[lev,N,h.q.hv.1,Q,J,B,A,ut,D,M,F,I,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,N,J,B,A,ur,yn,D,rb,M,F,I,ezr,erz,ar,t,y,K,s0x3]
   ·linarith only[lev,N,Q,J,B,A,ut,D,M,F,I,erz,az,ar,t,y,s0x2,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·linarith only[lev,N,B,A,ut,D,M,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x,s2x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[lev,N,J,B,ut,ur,D,rb,M,F,I,erz,az,t,y,s0x3,s2x1,s2x7]
    ·linarith only[lev,N,Q,J,B,ur,yn,D,M,F,I,erz,az,ar,t,y,K,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·linarith only[lev,S,N,A,ue,D,M,F,I,ezr,erz,ar,t,y,s0x3,s1x,s2x,s3x]
      ·linarith only[lev,N,re,A,ut,D,M,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[lev,N,J,B,A,ut,D,M,F,I,erz,az,t,y,s1x,s2x1,s2x7,s2x8]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,N,h.q.hv.2,B,A,D,rb,M,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,N,Q,J,B,ur,yn,D,M,F,I,erz,az,ar,t,y,K,s1x,s1x1]
    ·linarith only[lev,N,h.q.hv.2,Q,J,B,A,D,M,F,I,ezr,erz,ar,t,y,s0x3,s1x]
  ·linarith only[lev,U,B,A,ue,yn,D,rb,F,I,ezr,erz,kz,kwz,t,qz,y,K]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,N,J,B,ur,yn,D,rb,M,F,I,erz,az,ar,t,y,K,s0x,s0x1]
   ·linarith only[lev,N,B,A,ur,ue,yn,D,rb,M,F,I,erz,az,ar,t,y,K,s0x1]
   ·linarith only[lev,N,J,B,A,ut,ur,D,rb,M,F,I,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,N,J,B,A,ur,yn,D,rb,M,F,I,ezr,erz,ar,t,y,K,s0x3]
   ·linarith only[lev,N,Q,J,B,A,ur,yn,D,M,F,I,erz,az,ar,t,y,K,s0x3]
   ·linarith only[lev,N,Q,J,B,A,ur,D,rb,M,F,I,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,N,Q,J,B,A,ur,D,rb,M,F,I,ezr,erz,ar,t,y,s0x3]
  ·linarith only[lev,S,V,U,B,A,uk,ue,D,M,F,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,N,h.q.ha,U,B,A,ue,D,R,rb,F,I,ezr,erz,kwz,t,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0x|s0x
   ·linarith only[lev,S,N,V,U,B,A,ut,D,M,F,I,kz,kwz,t,y,s0x]
   ·linarith only[lev,S,V,U,B,A,uv,av,uk,D,R,M,F,I,kz,kwz,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.q.hi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,h.b0,D,h.so,B,A,uv,uk,F,M,J,I,hg,ie,ef,lf,y,s0x]
   ·linarith only[lev,K,h.b0,h.q.ha,D,h.so,B,A,uv,uk,F,M,J,I,gr,her,lf,y,s0x]
  ·linarith only[lev,K,h.b0,D,h.so,B,A,ut,uv,F,M,J,I,hg,ie,gr,j,y]
  ·linarith only[lev,K,h.b0,D,h.so,B,A,ut,uv,F,M,I,hg,ie,ef,gr,l,y]
  ·linarith only[lev,K,h.bi,D,B,A,uv,F,M,J,I,hg,ie,hw,ef,gr,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,h.q.hi,h.bi,K,D,I,B,A,av,uk,F,rb,J,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,D,I,B,A,uv,uk,ur,F,rb,J,hg,ie,hs,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,K,D,I,B,A,uv,uk,ur,F,rb,J,hg,ie,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,D,I,B,A,uk,ur,F,rb,J,hg,ie,hs,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,K,D,I,B,A,uk,ur,yn,cm,rb,J,h.q.hL,hs,rv,hX,lmu,y,g,h.oddLimit,s0x]
    ·linarith only[lev,D,I,B,A,uv,uk,ur,F,cm,rb,J,hs,rv,lmu,xmu,t,y,s0x]
   ·linarith only[lev,h.q.hi,D,I,B,A,uk,ur,yn,cm,rb,J,hs,rv,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,K,D,h.q.hs,I,B,A,um,uv,F,h.pay.floor,rb,J,h.q.hL,h.q.hX,hg,hs,y,s0x]
   ·linarith only[lev,D,I,B,A,uk,ur,F,rb,J,ie,hs,rv,hX,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.ha
  have M:=h.q.hX
  have N:=h.q.hc
  have Q:=h.b0
  have R:=h.q.hv.1
  have S:=h.so
  have U:=h.bi
  have V:=h.q.hs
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
   ·linarith only[lev,Q,K,D,S,B,A,av,uk,N,J,hg,high.eq,la,lb,y,t,l,x]
   ·linarith only[lev,F,Q,D,S,B,A,ut,av,N,J,I,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,F,Q,R,K,D,V,B,A,ut,N,J,M,hg,high.eq,la,y,t,l]
   ·linarith only[lev,F,Q,R,K,D,V,B,A,ut,N,J,I,M,hg,high.eq,la,y,t]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,F,Q,R,D,S,B,av,N,J,hg,high.eq,lm,la,y,t,l,x,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (12) with s1x|s1x
     ·linarith only[lev,F,Q,R,K,D,S,B,A,ut,N,J,hg,high.eq,y,t,l,x,s1x]
     ·linarith only[lev,F,Q,D,S,B,A,ut,av,cm,J,ie,high.eq,g,y,t,l,x,s1x]
    ·linarith only[lev,F,Q,K,D,S,B,A,ut,N,J,hg,high.eq,y,t,l,x,s0x1,s0x2]
    ·linarith only[lev,F,Q,R,K,D,B,A,ut,N,J,hg,high.eq,la,y,t,l,x,s0x1]
    ·linarith only[lev,F,Q,R,K,D,B,A,ut,N,J,hg,high.eq,la,y,t,l,x,s0x1]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,Q,K,D,S,B,A,ut,N,J,I,hg,high.eq,lm,la,y,t,x,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[lev,Q,R,K,S,B,A,ut,N,J,I,hg,ie,high.eq,y,t,x,s1x,s2x]
      ·linarith only[lev,F,Q,D,S,B,A,ut,av,cm,J,I,ie,high.eq,g,y,t,x,s2x]
     ·linarith only[lev,F,Q,S,B,A,ut,N,J,I,hg,high.eq,high.w2,la,y,t,x,s0x,s1x]
   ·linarith only[lev,F,U,K,D,B,A,ut,cm,J,M,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[lev,F,U,D,B,ut,av,cm,J,I,M,high.w2,high.w5,lm,g,y7,eq7,s0x,s0x1]
     ·linarith only[lev,F,U,K,D,A,ut,cm,J,I,M,high.eq,high.w2,high.w5,g,y7,eq7,s0x1,s0x3]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·linarith only[lev,F,U,D,A,ut,cm,J,I,M,high.w2,high.w5,lm,g,y7,eq7,s0x1,s0x3,s1x]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[lev,F,U,B,A,ut,cm,J,I,M,high.w2,high.w5,lm,g,y7,eq7,s0x3,s1x1,s1x6]
     ·linarith only[lev,U,D,A,ut,av,cm,J,I,M,ie,high.eq,high.w2,high.w5,g,y7,eq7,s0x3,s0x4]
     ·linarith only[lev,U,D,B,A,ut,cm,J,I,M,ie,high.w2,high.w5,lm,g,y7,eq7,s0x3,s0x4]
    ·linarith only[lev,F,U,K,D,B,A,ut,cm,h.pay.floor,J,I,M,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,F,Q,D,S,B,A,ut,av,J,I,M,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[lev,F,Q,D,S,B,A,av,J,I,M,high.eq,high.w2,lm,la,g,cg,y,s0x]
   ·linarith only[lev,F,Q,K,D,V,S,B,A,ut,J,high.w2,lm,g,cg,y,s0x,s0x2,s0x3]
   ·linarith only[lev,F,Q,K,D,B,A,ut,cm,J,I,M,high.w2,high.w5,lm,la,g,y,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,F,Q,K,D,V,B,ut,av,cm,J,I,M,high.w2,lm,la,lb,cg,y]
theorem rP32y60p1:Rules53 .p 32 ⟨2124363327,1899217386,-1783106475,497818435,975245120,-1098460102,-463516496,0,94182594,0,26782970,247449941,-381360706,31747258,3592758,18977034,54369258⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  have M:=h.pay.floor
  have N:=h.q.hr
  have Q:=h.q.he.2
  have R:=h.oddLimit
  have S:=h.q.hi
  have U:=h.so
  have V:=h.q.hv.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,S,J,U,A,B,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,J,h.q.ha,Q,U,A,B,ue,D,cm,M,ez,erz,kwz,l,x,qz,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,J,N,re,A,ue,D,K,F,I,ezr,erz,az,ar,t,y,s0x,s0x1]
   ·linarith only[lev,J,A,B,ut,ur,ue,D,rb,K,F,I,ezr,erz,ar,t,y,s0x1]
   ·linarith only[lev,J,V,N,h.q.he.1,A,ut,D,K,F,I,erz,az,ar,t,y,s0x,s0x3]
   ·linarith only[lev,J,N,A,B,ur,ue,yn,D,K,F,I,ezr,erz,ar,t,y,R,s0x3]
   ·linarith only[lev,J,V,N,A,ut,D,K,F,I,erz,az,ar,t,y,s0x,s0x2,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·linarith only[lev,J,A,B,ut,D,K,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x,s2x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[lev,J,A,ut,ue,D,M,rb,K,F,I,erz,az,t,y,s0x3,s2x1,s2x7]
    ·linarith only[lev,J,N,A,ur,ue,D,K,F,I,erz,az,ar,t,y,s0x3,s1x,s1x1]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·linarith only[lev,S,J,B,ut,D,K,F,I,ezr,erz,ar,t,y,s0x3,s1x,s2x,s3x]
      ·linarith only[lev,J,V,re,ut,D,K,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[lev,J,A,B,ut,ue,D,K,F,I,erz,az,t,y,s0x3,s1x,s2x7,s2x8]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,J,A,B,ut,ue,D,K,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,J,N,A,ur,ue,D,K,F,I,erz,az,ar,t,y,s0x3,s1x,s1x1]
    ·linarith only[lev,J,re,A,B,ut,D,K,F,I,ez,ezr,erz,ar,t,y,s0x3,s1x]
  ·linarith only[lev,S,J,Q,U,A,B,ue,D,M,F,I,erz,kwz,az,t,qz,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,J,N,A,ur,ue,yn,D,K,F,I,erz,az,ar,t,y,R,s0x,s0x1]
   ·linarith only[lev,J,A,B,ut,ur,ue,D,rb,K,F,I,erz,az,ar,t,y,s0x1]
   ·linarith only[lev,J,N,A,B,ut,ur,ue,D,K,F,I,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,J,A,B,ur,ue,yn,D,rb,K,F,I,ezr,erz,ar,t,y,R,s0x3]
   ·linarith only[lev,J,N,A,B,ut,ur,ue,D,K,F,I,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,J,A,B,ut,ue,D,M,rb,K,F,I,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,J,A,B,ut,ur,ue,D,rb,K,F,I,ezr,erz,ar,t,y,s0x3]
  ·linarith only[lev,S,h.q.ha,Q,U,A,B,ue,D,M,K,F,ezr,kz,kwz,t,x,y]
  ·linarith only[lev,h.q.ha,Q,U,A,B,ue,D,M,F,I,ez,erz,kz,kwz,t,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0x|s0x
   ·linarith only[lev,J,Q,U,A,ut,uk,D,K,F,I,ez,kz,kwz,t,y,s0x]
   ·linarith only[lev,S,h.b0,Q,U,A,ut,uv,uk,D,K,F,I,ez,kz,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.pay.pos
  have I:=h.q.hX
  have J:=h.q.ha
  have K:=h.q.hi
  have M:=h.b0
  have N:=h.cz
  have Q:=h.q.hL
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,M,h.q.hK,J,D,h.so,F,A,uv,ue,cm,B,N,Q,I,her,lf,y,s0x]
   ·linarith only[lev,M,J,D,h.so,F,A,uv,av,uk,cm,B,N,Q,I,ef,her,y,s0x]
  ·linarith only[lev,K,M,J,D,h.so,F,A,uv,cm,B,N,Q,I,ef,gr,her,j,y]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,M,J,D,F,A,uv,ue,cm,B,N,I,ef,her,lf,t,l,y,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·linarith only[lev,K,M,D,F,A,ut,av,cm,B,N,I,ef,her,t,l,y,s0x,s1x]
    ·have s1x6:1≤e:=by have:=K;omega
     linarith only[lev,K,M,D,h.so,F,ut,av,h.q.hc,N,I,hg,her,t,l,y,s0x,s1x1,s1x3]
  ·linarith only[lev,K,M,h.q.hv.2,J,D,A,uv,cm,B,N,Q,I,hw,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.ha
  have J:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have Q:=h.b0
  have R:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=R;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,R,I,D,K,B,A,ut,av,uk,ue,J,N,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,Q,I,D,K,B,A,uv,ue,J,F,N,hg,hs,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,R,Q,I,D,K,B,A,uv,ue,J,F,N,hg,hs,xmu,t,l,y,s0x]
    ·linarith only[lev,Q,I,D,K,B,A,uv,ue,J,F,N,hg,hs,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,Q,I,D,K,B,A,uv,ue,cm,rb,N,hs,rv,lmu,xmu,x,y,g,s0x]
    ·linarith only[lev,Q,I,D,K,B,A,ue,cm,F,rb,N,hs,rv,lmu,xmu,t,y,g,s0x]
   ·linarith only[lev,R,Q,D,re,K,B,A,ue,cm,rb,N,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,I,D,h.q.hs,K,B,A,um,uv,J,F,rb,N,h.q.hL,h.q.hX,hg,hs,y,s0x]
   ·linarith only[lev,Q,I,D,K,B,A,uv,ue,J,F,N,hs,rv,hX,lmu,xmu,g,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.q.hc
  have N:=h.b0
  have Q:=h.pay.floor
  have R:=h.q.hv.1
  have S:=h.q.ha
  have U:=h.so
  have V:=h.bi
  have W:=h.mains60
  have y0:=h.q.hv.2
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
   ·linarith only[lev,N,B,U,A,D,ut,ue,M,Q,J,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,F,N,B,A,D,ut,ue,M,Q,J,I,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,F,N,R,B,U,A,ut,av,M,J,K,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,F,N,S,B,h.q.hs,A,ut,av,M,J,I,K,hg,high.eq,lm,la,y,t]
   ·rcases W high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,F,N,R,B,U,A,ut,av,M,J,hg,high.eq,la,y,t,l,x,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (12) with s1x|s1x
     ·linarith only[lev,F,N,R,S,B,A,ut,av,M,J,hg,high.eq,la,y,t,l,x,s1x]
     ·linarith only[lev,F,N,B,U,A,D,ut,uv,cm,J,high.eq,la,y,t,l,x,s0x2,s1x]
    ·linarith only[lev,F,N,R,B,A,ut,av,M,J,hg,high.eq,la,y,t,l,x,s0x,s0x2]
    ·linarith only[lev,N,R,B,A,ut,av,M,J,hg,high.eq,lm,la,y,t,l,x,s0x1,s0x2]
    ·linarith only[lev,N,R,B,A,ut,av,M,J,hg,high.eq,lm,la,y,t,l,x,s0x1,s0x2]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,F,N,R,S,B,A,ut,av,M,J,I,hg,high.eq,la,y,t,x,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·linarith only[lev,F,N,U,A,ut,uv,M,J,I,high.eq,high.w2,lm,la,y,t,x,s0x,s1x]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2x|s2x
      ·rcases W high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,F,N,B,U,A,uv,av,cm,J,I,high.eq,lm,la,y,t,x,s0x,s3x]
       ·linarith only[lev,F,N,B,U,A,ut,av,M,J,I,hg,high.eq,la,y,t,x,s0x,s3x]
       ·linarith only[lev,F,N,B,U,A,ut,av,M,J,I,hg,high.eq,la,y,t,x,s0x,s3x]
       ·linarith only[lev,F,N,U,A,ut,av,M,J,I,lm,la,y,t,x,s0x,s3x1,s3x2,s3x3]
       ·linarith only[lev,F,N,U,A,ut,av,M,J,I,lm,la,y,t,x,s0x,s3x1,s3x2,s3x3]
      ·linarith only[lev,F,N,B,U,A,ut,av,ya,M,J,I,hg,high.eq,la,y,t,x,s0x,s2x]
   ·linarith only[lev,F,V,B,A,D,ut,av,cm,Q,J,K,high.w2,high.w5,lm,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases W high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
     ·linarith only[lev,V,B,A,uv,av,cm,Q,J,I,K,high.w2,high.w5,lm,la,g,y7,eq7,s0x1]
     ·linarith only[lev,V,y0,S,ut,av,cm,J,I,K,high.eq,high.w2,high.w5,g,y7,eq7,s0x1,s0x2,s0x3]
     ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
      ·rcases step53 i 0 with s2x|s2x
       ·linarith only[lev,V,B,ut,av,cm,J,I,K,high.eq,high.w5,lm,g,y7,eq7,s0x,s0x3,s1x,s2x]
       ·linarith only[lev,V,B,ut,cm,J,I,K,high.w2,high.w5,lm,g,y7,eq7,s0x,s0x1,s0x3,s1x,s2x]
      ·have s1x6:1≤e:=by have:=F;omega
       linarith only[lev,F,V,B,ut,cm,J,I,K,high.eq,high.w2,high.w5,g,y7,eq7,s0x3,s1x,s1x1,s1x5]
     ·linarith only[lev,V,y0,S,B,A,ut,av,cm,J,I,K,high.w2,high.w5,lm,g,y7,eq7,s0x3]
     ·linarith only[lev,V,y0,S,B,A,ut,av,cm,J,I,K,high.w2,high.w5,lm,g,y7,eq7,s0x3]
    ·linarith only[lev,V,S,B,A,D,ut,av,cm,Q,J,I,K,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0x|⟨s0x,s0x2⟩|s0x
   ·linarith only[lev,N,B,A,D,ut,av,Q,J,I,K,high.w2,high.w5,lm,la,g,cg,y,s0x]
   ·linarith only[lev,F,N,B,A,D,ut,av,J,K,high.eq,high.w2,lm,la,g,cg,y,s0x,s0x2]
   ·linarith only[lev,F,V,B,A,D,ut,av,J,I,K,high.w2,high.w5,lm,la,g,cg,y,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0x|⟨s0x,s0x2,s0x3⟩|s0x
   ·linarith only[lev,F,N,B,A,D,ut,av,J,I,K,high.eq,high.w2,lm,la,g,cg,y,s0x]
   ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with s2x|s2x
     ·linarith only[lev,F,N,S,B,A,D,av,J,high.w2,high.w5,lm,la,g,cg,y,s0x2,s0x3,s2x]
     ·linarith only[lev,F,N,B,U,A,ut,av,cm,J,lm,la,g,y,s0x,s0x2,s0x3,s1x,s2x]
    ·have s1x6:1≤e:=by have:=F;omega
     linarith only[lev,F,B,A,ut,av,J,high.eq,high.w2,lm,la,g,cg,y,s0x2,s0x3,s1x,s1x1,s1x3]
   ·linarith only[lev,F,N,B,A,D,ut,av,cm,J,I,K,high.w2,high.w5,lm,la,g,y,s0x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,B,A,D,uv,av,ue,cm,Q,J,I,K,high.w2,high.w5,lm,la,cg,y]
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
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
theorem activeP32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨2133898588,1896037278,-1780097976,501017068,969570819,-890661866,-424659799,0,131395609,1744129015,26737958,272458410,-463987283,48412671,30984022,10584980,51383063⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨2124363327,1899217386,-1783106475,497818435,975245120,-1098460102,-463516496,0,94182594,0,26782970,247449941,-381360706,31747258,3592758,18977034,54369258⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.sn,b.dn,b.r6,b.n1,b.p15,b.ht,b.ha,b.un,b.p16,b.p14,band.cap,b.op1,fee,band.cc,p2,b.cor,band.xx,b.p11,b.p10,b.p9,b.p8,b.n3]
    rw[max_eq_right cut] at fee
    linarith only[b.n3,fee,b.un,b.dn,b.p17,b.hb,b.ht,b.p14,p2,b.sn,band.cap,b.op1,b.n1,b.p15,b.ha,band.xx,b.p8,b.n0,mn,band.cc,b.p11,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.dn,b.op2,b.p11,b.n1,band.cap,b.r6,b.ixn,b.p8,fee,b.p14,b.s,b.p10,band.cc,b.tn,b.un,b.p16,b.p9,b.n3,band.xx,b.p15,p2,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,b.dn,mn,band.xx,b.n3,b.p10,b.tn,cut,b.op2,b.p14,b.p8,fee,b.un,band.cc,band.cap,b.p11,b.n1,b.p15,p2,b.hz]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.n1,b.p17,band.xx,b.hz,p0,b.p11,b.tn,b.p10,b.un,b.ixn,b.p16,b.p15,b.p14,b.op1,b.p9,b.r6,b.n3,band.cc,p2,fee,band.cap,i2,b.dn]
      · linarith only[b.r6,band.cc,b.n1,b.p9,p2,fee,b.p16,b.un,b.dn,b.p17,b.p11,i2,b.p14,b.p15,b.p10,b.n3,i0,p0,b.tn,b.ixn,b.op1,b.hz,band.xx]
      · linarith only[b.r6,b.p17,b.n3,fee,p0,b.p15,p2,band.cc,b.n1,b.p9,b.p11,b.p16,b.ixn,i2,b.p10,b.tn,b.cor,b.p14,b.op1,band.xx,b.un,b.dn,b.hz]
      · linarith only[b.r6,b.p15,b.dn,b.tn,b.ixn,b.op1,b.p11,b.p14,p1,fee,b.n1,p0,b.p17,band.cc,p2,b.p10,band.xx,b.p9,i2,b.un,b.p16,b.n3,b.hz]
      · linarith only[p2,p1,b.p16,band.xx,b.ixn,b.op1,p0,b.p17,b.p15,b.p14,b.n3,b.p11,b.dn,band.cc,b.un,b.tn,b.p10,b.r6,fee,i2,b.n1,b.p9,b.hz]
      · linarith only[b.p17,b.p14,b.p16,p1,i0,b.dn,band.cap,band.cc,b.r6,b.n1,fee,b.p10,p2,b.n3,b.p11,b.un,b.p15,b.short39,b.p9,b.ixn,b.tn,band.xx]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[p2,b.p15,b.dn,mn,b.p8,b.op1,band.cap,b.n3,i2,b.p11,b.p9,b.n1,band.cc,p0,b.un,band.xx,b.tn,b.p10,fee,b.hz,cut]
    · linarith only[b.n1,b.p8,b.op1,b.p9,p0,i0,mn,b.n3,fee,b.un,cut,i2,band.xx,b.tn,b.dn,b.p10,b.p15,p2,b.p11,band.cc,b.hz]
    · linarith only[b.op1,b.p15,p0,b.dn,b.n3,cut,b.p9,b.p10,b.p11,b.un,b.n0,p2,b.n1,i2,mn,fee,band.cc,b.p8,b.tn,band.xx,b.hz]
    · linarith only[p2,b.p9,p0,i2,fee,band.xx,b.op1,b.tn,b.p15,band.cc,cut,b.dn,b.p8,p1,mn,b.p11,b.un,b.p10,b.n3,b.n1,b.hz]
    · linarith only[b.dn,b.n3,fee,b.p15,p0,b.p10,b.p9,p2,cut,b.p11,b.p8,band.xx,band.cc,i2,b.n1,b.tn,b.un,b.op1,mn,p1,b.hz]
    · linarith only[b.n1,b.n3,p1,band.cap,mn,b.p11,p2,b.p10,b.dn,b.un,b.p9,band.xx,b.p8,b.p15,b.tn,cut,i0,fee,band.cc,b.short39]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[fee,b.n0,b.tn,gn,b.op1,band.cc,band.cap,b.cor,b.hz,b.p10,b.p8,b.s,band.xx,i2,p0,b.ha,jn,b.dn,b.p14,b.r6,b.p9,b.p11,b.p15,u0,b.sn,b.p16,failure]
      · linarith only[ln,b.n3,u0,failure,b.r6,b.op1,b.p15,fee,b.ixn,b.p9,i0,b.p16,jn,b.s,b.dn,i2,b.p14,p0,band.cc,b.p11,b.tn,gn,b.p10,band.xx,b.p17,b.hz]
      · linarith only[b.n0,b.r6,b.p14,b.op2,b.sn,fee,b.dn,b.cor,i1,gn,i2,p0,band.cc,b.p11,b.tn,b.p9,b.p15,failure,b.p8,b.p10,jn,u0,band.xx,b.ha,b.s,b.p16,b.hz]
      · linarith only[b.r6,failure,p0,b.n0,u0,i2,band.cc,b.p16,b.ha,b.p17,b.sn,b.p11,p2,b.p10,band.xx,fee,b.bn,b.tn,p1,jn,b.p9,b.p14,b.n3,b.dn,gn,b.p15]
      · linarith only[b.p14,u0,b.sn,b.p17,b.n3,b.p16,b.n0,p0,b.p10,band.cc,b.op2,jn,p1,fee,i2,gn,b.r6,b.p9,band.xx,b.p11,b.p15,failure,b.ha,b.s,b.dn,b.tn,b.hz]
      · linarith only[b.n0,fee,b.sn,b.p16,b.p11,mn,gn,b.bn,b.p10,p1,b.p15,b.cor,b.s,jn,band.xx,b.p8,b.tn,u0,i0,b.r6,b.p9,b.ha,band.cc,failure,b.dn]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.p8,failure,b.p9,b.n3,b.p11,b.s,mn,cut,b.dn,b.sn,b.tn,gn,p0,b.p15,i2,band.cc,band.cap,jn,b.ha,b.bn,fee,u0,b.n0,band.xx,b.p10]
    · linarith only[i0,failure,mn,b.dn,cut,gn,b.tn,i2,b.p15,fee,b.n0,b.n3,b.p9,b.p11,jn,p0,b.s,band.xx,b.ha,b.sn,b.op1,b.p8,u0,band.cc,b.hz,b.p10]
    · linarith only[b.n0,b.op3,b.p11,b.cor,i2,b.n1,cut,b.tn,fee,b.p9,b.p10,b.p8,gn,u0,failure,b.sn,mn,b.p15,jn,band.xx,p0,b.s,band.cc,b.ha,b.dn,b.hz]
    · linarith only[b.op2,b.n0,p1,u0,fee,gn,band.cc,b.ha,b.dn,cut,b.p10,b.sn,band.xx,b.p9,b.cor,mn,b.tn,b.s,i2,b.p15,b.p8,jn,failure,p0,b.hz,b.p11]
    · linarith only[b.n0,b.sn,b.p8,mn,band.cc,b.s,b.op2,gn,band.xx,u0,b.p10,jn,b.p11,b.ha,fee,b.p15,i2,b.dn,p1,failure,b.tn,b.cor,cut,p0,b.p9,b.hz]
    · linarith only[b.p8,b.s,b.n0,band.cc,b.ha,b.sn,p1,b.cor,band.xx,b.tn,b.p9,fee,b.p15,jn,gn,b.p11,b.p10,i0,b.dn,b.op2,u0,mn,cut,failure,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.op1,b.short39,b.p17,band.cc,b.dn,jt,b.bn,p2,lm,b.n0,b.cor,b.sn,b.p11,fee,b.p15,b.n3,b.un,b.p16,b.ha,failure,band.cap,b.hb,b.p14,gn,band.xx,b.r6,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[p2,b.n0,b.dn,b.p14,b.hb,jt,b.p17,gn,b.p8,b.tn,fee,b.op1,b.n3,b.p15,band.xx,b.p11,b.un,b.ha,failure,band.cap,p0,b.sn,b.bn,lm,band.cc,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p10,p2,b.n0,jn,fee,band.cc,b.n1,b.p15,band.xx,b.r6,b.p16,b.p8,b.un,b.p17,b.p14,b.p9,b.p11,band.cap,b.bn,b.dn,b.op1,b.tn,b.s,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.dn,b.p9,b.sn,b.p14,b.n0,band.cc,failure,b.bn,lm,mn,b.p11,b.p8,b.un,b.op1,b.hb,p2,b.p17,band.xx,fee,gn,b.n3,band.cap,b.n1,b.p15,b.tn,b.hz]
