import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rG64y60p0:Rules53 .g 64 ⟨2133898588,1896033670,-1780097976,430051462,1040536425,-467910251,-341509687,0,65698524,1166934870,26737958,349516270,-531931207,2120,49939122,25246297,28493106⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.he.1
  have F:=h.pay.pos
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.oddLimit
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hr
  have R:=h.pay.floor
  have S:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,S,N,h.so,F,A,ur,ue,yn,B,M,ezr,erz,l,x,y,K]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,N,Q,D,F,ur,B,M,I,J,ezr,erz,az,ar,t,y,s0,s01]
   ·linarith only[lev,N,Q,D,F,A,ur,B,rb,M,I,J,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,N,Q,D,F,A,ut,B,M,I,J,erz,az,ar,t,y,s02,s03]
   ·linarith only[lev,N,D,F,A,ur,yn,B,rb,M,I,J,ezr,erz,ar,t,y,K,s03]
   ·linarith only[lev,N,Q,D,F,A,ut,B,M,I,J,ezr,erz,az,t,y,s02,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,N,h.q.hv.2,D,A,B,R,rb,M,I,J,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,N,Q,D,F,ur,B,M,I,J,erz,az,ar,t,y,s03,s1,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 w (-1) with s3|s3
      ·rcases step53 w (-2) with s4|s4
       ·linarith only[lev,N,Q,D,A,yn,B,M,I,J,ezr,erz,t,y,K,s03,s1,s2,s4]
       ·linarith only[lev,S,N,A,ue,yn,B,M,I,J,ezr,ar,t,y,K,s03,s1,s2,s4]
      ·linarith only[lev,S,N,A,ue,yn,B,M,I,J,ezr,ar,t,y,K,s03,s1,s2,s3]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,S,N,D,A,ut,B,M,I,J,erz,az,t,y,s03,s1,s21,s27]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,N,D,A,ur,yn,B,rb,M,I,J,ezr,erz,ar,t,y,K,s03,s1]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,N,D,F,ut,uv,B,rb,M,I,J,erz,ar,t,y,s03,s11,s17]
  ·linarith only[lev,N,h.q.hv.1,h.q.hv.2,Q,ut,B,R,rb,M,I,J,ezr,erz,az,ar,t,y]
  ·linarith only[lev,N,Q,D,F,ut,ur,B,rb,M,I,J,ezr,erz,az,ar,t,y]
  ·linarith only[lev,h.q.ha,h.q.he.2,h.so,F,A,uv,av,ue,B,R,M,I,J,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.he.1
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.ha
  have N:=h.q.hi
  have Q:=h.cz
  have R:=h.b0
  have S:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,h.bi,h.q.hK,M,S,D,A,uv,uk,I,B,Q,J,K,hg,ie,lf,y,s0]
   ·linarith only[lev,N,R,M,F,S,D,A,uv,uk,I,B,Q,J,K,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only[lev,N,R,M,F,S,D,A,uv,I,B,Q,J,hg,ie,gr,t,y,x]
   ·linarith only[lev,N,R,F,S,D,A,uv,uk,I,Q,J,K,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,N,R,M,F,S,D,A,uv,I,B,Q,K,hg,ef,gr,lf,y2,l]
   ·linarith only[lev,N,R,M,F,D,A,uv,I,B,Q,J,K,hg,ef,gr,lf,z3,y]
  ·linarith only[lev,R,F,D,A,ut,uv,av,I,B,Q,J,K,hg,ef,gr,lf,t,y]
  ·linarith only[lev,N,h.bi,M,F,A,uv,I,B,Q,J,K,ie,hw,ef,gr,lf,t,y]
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
   ·rcases nu with s0|s0
    ·linarith only[lev,h.bi,K,D,I,B,A,uv,av,uk,F,rb,J,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,D,I,B,A,uv,uk,ur,F,rb,J,hg,ie,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,K,D,I,B,A,uv,uk,ur,F,rb,J,hg,ie,hs,lmu,xmu,l,y,s0]
    ·linarith only[lev,D,I,B,A,uv,uk,ur,F,rb,J,hg,ie,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,K,D,I,B,A,uk,ur,cm,rb,J,h.q.hL,ie,hs,rv,hX,lmu,y,g,s0]
    ·linarith only[lev,D,I,B,A,uk,ur,F,rb,J,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only[lev,h.q.hi,h.bi,D,I,B,A,ur,yn,cm,rb,J,hs,rv,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,h.bi,K,D,I,B,A,uv,uk,ur,F,rb,J,h.q.hL,hg,hs,hL,hX,y,s0]
   ·linarith only[lev,D,I,B,A,uk,ur,F,rb,J,ie,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hX
  have F:=h.pay.pos
  have I:=h.q.hi
  have J:=h.cz
  have K:=h.q.hL
  have M:=h.q.ha
  have N:=h.bi
  have Q:=h.b0
  have R:=h.so
  have S:=h.q.hc
  have U:=h.q.hp
  have V:=h.mains60
  have W:=h.pay.floor
  have y0:=h.q.hv.1
  have y1:=h.vCases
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
   ·linarith only[lev,Q,M,B,R,F,A,av,uk,S,J,hg,high.eq,la,lb,y,t,l,x]
   ·linarith only[lev,I,Q,B,R,F,A,ut,av,S,J,K,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,I,Q,B,R,F,A,ut,av,S,J,D,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 U (by decide) (28) with s0|s0
    ·linarith only[lev,I,Q,y0,M,B,F,A,ut,S,J,K,D,hg,high.eq,la,y,t,s0]
    ·linarith only[lev,I,Q,B,R,F,A,ut,av,cm,J,K,D,ie,high.eq,g,y,t,s0]
   ·linarith only[lev,I,Q,B,R,F,A,ut,av,S,J,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 U (by decide) (21) with s0|s0
    ·linarith only[lev,I,Q,y0,M,B,F,A,ut,S,J,K,hg,high.eq,la,y,t,x,s0]
    ·rcases y1 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 U (by decide) (22) with s4|s4
        ·linarith only[lev,Q,y0,M,R,F,A,ut,S,J,K,hg,high.eq,la,y,t,x,s2,s4]
        ·linarith only[lev,I,Q,B,R,F,A,ut,av,cm,J,K,ie,high.eq,g,y,t,x,s4]
       ·linarith only[lev,I,Q,R,F,A,ut,S,J,K,hg,high.eq,la,y,t,x,s0,s1,s3]
      ·linarith only[lev,Q,y0,M,B,R,F,A,ut,cm,J,K,ie,high.eq,y,t,x,s0,s2]
     ·have s16:1≤e:=by have:=I;omega
      linarith only[lev,I,Q,R,F,A,ut,S,J,K,hg,high.eq,high.w2,y,t,x,s0,s11,s16]
   ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[lev,I,N,M,B,F,av,cm,J,D,high.w2,high.w5,lm,g,y,t,l,s0,s01]
    ·rcases y1 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (20) with s2|s2
      ·linarith only[lev,N,M,B,A,ut,cm,J,D,high.w2,high.w5,lm,g,y,t,l,s01,s03,s2]
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 U (by decide) (21) with s4|s4
        ·linarith only[lev,N,M,A,ut,S,J,D,hg,high.w2,high.w5,lm,y,t,l,s01,s03,s3,s4]
        ·linarith only[lev,I,N,A,ut,cm,J,D,ie,high.eq,high.w2,g,y,t,l,s01,s03,s1,s4]
       ·linarith only[lev,N,A,ut,av,cm,J,D,high.eq,high.w2,g,y,t,l,s02,s03,s1,s2,s3]
     ·have s16:1≤e:=by have:=I;omega
      linarith only[lev,N,A,ut,cm,J,D,high.eq,high.w2,high.w5,g,y,t,l,s02,s03,s1,s11,s16]
    ·rcases y1 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 U (by decide) (20) with s3|s3
       ·linarith only[lev,N,M,B,A,ut,cm,J,D,high.w2,high.w5,lm,g,y,t,l,s01,s03,s3]
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·linarith only[lev,I,N,A,ut,cm,J,D,high.eq,high.w2,high.w5,g,y,t,l,s01,s03,s4,s5]
         ·linarith only[lev,I,N,A,ut,cm,J,D,high.eq,lm,g,y,t,l,s03,s1,s3,s4,s5]
        ·rcases splitGap53 U (by decide) (21) with s5|s5
         ·linarith only[lev,N,h.q.he.2,A,ut,cm,J,D,high.w5,lm,g,y,t,l,s03,s1,s2,s4,s5]
         ·rcases step53 e 0 with s6|s6
          ·linarith only[lev,I,N,A,ut,cm,J,D,high.w5,lm,g,y,t,l,s01,s03,s1,s5,s6]
          ·linarith only[lev,I,N,A,ut,cm,J,D,high.w2,high.w5,lm,g,y,t,l,s03,s1,s5,s6]
      ·linarith only[lev,N,h.q.he.2,A,ut,cm,J,D,high.w2,high.w5,lm,g,y,t,l,s01,s03,s1,s2]
     ·have s16:1≤e:=by have:=I;omega
      linarith only[lev,I,N,A,ut,cm,J,D,high.eq,high.w2,high.w5,g,y,t,l,s03,s1,s11,s16]
    ·linarith only[lev,N,M,B,A,ut,cm,J,D,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
    ·linarith only[lev,N,M,B,A,ut,cm,J,D,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,I,N,B,F,ut,av,cm,J,K,D,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
     ·linarith only[lev,I,N,M,B,A,ut,av,cm,J,K,D,high.w2,high.w5,la,g,y7,eq7,s03]
     ·linarith only[lev,I,N,B,R,A,ut,cm,W,J,K,D,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,I,N,M,B,A,ut,av,cm,J,K,D,high.w2,high.w5,la,g,y7,eq7,s04]
     ·linarith only[lev,I,N,B,R,A,ut,cm,W,J,K,D,high.w2,high.w5,lm,g,y7,eq7,s04]
    ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,N,B,F,ut,av,cm,W,J,K,D,high.w2,high.w5,lm,g,y,ge8,s0,s01]
     ·linarith only[lev,I,Q,M,B,A,ut,cm,J,K,D,high.w2,high.w5,lm,la,g,y,ge8,s03]
     ·linarith only[lev,I,N,B,R,A,ut,cm,J,K,D,high.w2,high.w5,lm,la,g,y,ge8,s03]
     ·linarith only[lev,I,Q,M,B,A,ut,cm,J,K,D,high.w2,high.w5,lm,la,g,y,ge8,s04]
     ·linarith only[lev,I,N,B,R,A,ut,cm,J,K,D,high.w2,high.w5,lm,la,g,y,ge8,s04]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,I,Q,M,B,R,F,A,av,J,K,D,high.eq,high.w2,lm,g,cg,y,s0]
   ·linarith only[lev,I,Q,M,B,R,F,A,av,J,D,high.eq,high.w2,lm,g,cg,y,s0,s02]
   ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·linarith only[lev,I,N,B,F,uv,av,J,K,D,high.w2,high.w5,lm,g,cg,y,s0,s1,s11]
    ·linarith only[lev,I,N,M,B,A,ut,J,K,D,high.eq,high.w2,high.w5,g,cg,y,s0,s11,s13]
    ·linarith only[lev,I,N,F,A,ut,J,K,D,ie,high.w2,high.w5,lm,g,cg,y,s0,s11,s13]
    ·linarith only[lev,N,M,B,A,ut,J,K,D,ie,high.eq,high.w2,high.w5,g,cg,y,s0,s13,s14]
    ·linarith only[lev,I,N,B,F,A,ut,J,K,D,high.w2,high.w5,lm,g,cg,y,s0,s13,s14]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,I,Q,B,R,F,A,av,J,K,D,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,I,M,B,R,F,A,uv,av,J,high.eq,high.w2,lm,la,cg,y,s0,s02,s03]
   ·linarith only[lev,I,N,M,B,F,A,ut,cm,J,K,D,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,I,Q,M,B,F,A,uv,av,cm,J,K,D,high.w2,lm,la,lb,cg,y]
theorem rG64y60p1:Rules53 .g 64 ⟨1964314735,1952593300,-1833603898,479111778,1035505669,-1514613207,-368557484,0,59736077,1323532917,27538495,183776488,-519254166,2120,42289243,24505361,30731471⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.pay.floor
  have K:=h.cz
  have M:=h.bi
  have N:=h.q.hv.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,M,B,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,M,N,re,B,ut,ue,D,K,F,I,ezr,erz,az,ar,t,y,s01]
   ·linarith only[lev,M,B,A,ue,D,J,rb,K,F,I,ez,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,M,N,B,ut,ue,D,K,F,I,ezr,erz,az,ar,t,y,s0,s03]
   ·linarith only[lev,M,re,B,A,ue,D,rb,K,F,I,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,M,N,re,B,ut,ue,D,K,F,I,ez,ezr,erz,az,t,y,s03]
   ·linarith only[lev,h.q.hi,M,re,A,un,ay,D,rb,K,F,I,ez,ezr,erz,t,y,h.oddLimit,s03]
   ·linarith only[lev,M,h.q.he.2,A,ut,ue,D,rb,K,F,I,ez,ezr,erz,ar,t,y,s03]
  ·linarith only[lev,M,N,h.q.hv.2,h.q.hr,re,ut,D,J,rb,K,F,I,ezr,erz,az,t,y]
  ·linarith only[lev,M,re,B,ut,ue,D,J,rb,K,F,I,ezr,erz,az,ar,t,y]
  ·linarith only[lev,h.q.he.2,h.so,B,A,uv,av,uk,ue,D,J,K,F,I,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.pay.floor
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.ha
  have K:=h.q.hX
  have M:=h.q.he.1
  have N:=h.b0
  have Q:=h.cz
  have R:=h.q.hi
  have S:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,N,h.q.hv.2,h.q.hK,J,S,A,uv,F,D,Q,I,K,hg,ie,her,lf,y,s0]
   ·linarith only[lev,R,N,J,M,S,B,A,uv,uk,F,D,Q,I,K,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,N,S,B,A,uv,uk,F,Q,I,hg,ie,ef,her,lf,y,x,s0]
    ·linarith only[lev,R,N,J,M,S,B,A,uv,av,F,Q,I,gr,her,t,y,x,s0]
   ·linarith only[lev,N,J,S,B,A,uv,uk,F,D,Q,I,K,ef,gr,her,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,R,N,J,S,B,A,uv,F,D,Q,K,hg,ef,gr,her,lf,y2,l]
   ·linarith only[lev,R,N,J,M,B,A,uv,F,D,Q,I,K,hg,ef,gr,lf,z3,y]
  ·linarith only[lev,N,M,B,A,uv,uk,F,Q,I,K,hg,ie,ef,gr,lf,t,y]
  ·linarith only[lev,N,J,B,A,uv,F,D,Q,I,K,ie,hw,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.so
  have I:=h.cz
  have J:=h.b0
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
   ·rcases nu with s0|s0
    ·linarith only[lev,J,K,F,B,A,uv,uk,ue,D,h.pay.floor,rb,I,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,J,F,B,A,uv,uk,ue,D,rb,I,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,K,F,B,A,uv,uk,ue,D,rb,I,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,J,F,B,A,uv,uk,ue,D,rb,I,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,K,F,B,A,uv,uk,ue,cm,rb,I,h.q.hL,hs,rv,hX,lmu,y,g,s0]
    ·linarith only[lev,J,F,B,A,uv,uk,ue,D,rb,I,hg,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only[lev,h.q.hi,J,F,B,A,ut,uv,uk,ue,cm,I,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,h.q.hv.2,K,h.q.he.2,h.q.hs,F,B,A,uv,D,h.pay.floor,rb,I,h.q.hL,h.q.hX,hg,hs,y,s0]
   ·linarith only[lev,J,F,B,A,uv,uk,ue,D,rb,I,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.hX
  have D:=h.cz
  have F:=h.q.hi
  have I:=h.q.he.1
  have J:=h.q.hL
  have K:=h.pay.floor
  have M:=h.pay.pole.1
  have N:=h.bi
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.b0
  have U:=h.q.he.2
  have V:=h.so
  have W:=h.q.hp
  have y0:=h.mains60
  have y1:=h.q.hv.1
  have y2:=h.vCases
  have y3:=h.q.hv.2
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
   ·linarith only[lev,S,Q,V,A,M,uv,av,uk,R,D,hg,high.eq,la,lb,y,t,l,x]
   ·linarith only[lev,F,S,Q,I,A,M,ut,av,R,D,J,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,F,S,Q,I,h.q.hs,A,ut,av,R,D,B,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 W (by decide) (28) with s0|s0
    ·linarith only[lev,S,y1,Q,I,V,A,ut,av,R,D,J,B,hg,high.eq,la,y,t,s0]
    ·linarith only[lev,F,S,I,V,A,M,ut,av,cm,D,J,B,ie,high.eq,g,y,t,s0]
   ·linarith only[lev,F,S,I,V,A,M,ut,av,R,D,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 W (by decide) (21) with s0|s0
    ·linarith only[lev,S,y1,Q,I,V,A,ut,av,R,D,J,hg,high.eq,la,y,t,x,s0]
    ·rcases y2 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 W (by decide) (22) with s4|s4
        ·linarith only[lev,S,y1,Q,V,A,ut,av,R,D,J,hg,high.eq,la,y,t,x,s2,s4]
        ·linarith only[lev,F,S,Q,I,V,A,M,av,R,D,J,ie,high.eq,high.w2,y,t,x,s4]
       ·rcases y0 high with ⟨s4,s41⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43,s44⟩|⟨s4,s41,s42,s43,s44⟩
        ·linarith only[lev,F,S,V,A,av,R,D,J,high.eq,high.w2,la,y,t,x,s0,s1,s3,s4]
        ·linarith only[lev,F,S,V,A,ut,av,R,D,J,hg,high.eq,la,y,t,x,s0,s3,s4]
        ·linarith only[lev,F,S,V,A,ut,av,R,D,J,hg,high.eq,la,y,t,x,s0,s3,s42]
        ·linarith only[lev,F,S,V,A,ut,av,R,D,J,high.eq,la,y,t,x,s0,s1,s3,s41]
        ·linarith only[lev,F,S,V,A,ut,av,R,D,J,high.eq,la,y,t,x,s0,s1,s3,s41]
      ·linarith only[lev,S,Q,V,A,M,ut,av,R,D,J,ie,high.eq,lm,y,t,x,s0,s2]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[lev,F,S,V,A,ut,av,R,D,J,hg,high.eq,la,y,t,x,s0,s11,s13]
   ·rcases y0 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,F,N,Q,I,A,av,cm,D,B,high.w2,high.w5,lm,g,y,t,l,s01,s1]
     ·rcases splitGap53 W (by decide) (20) with s2|s2
      ·linarith only[lev,N,y3,Q,U,A,av,cm,D,B,high.w2,high.w5,lm,g,y,t,l,s01,s2]
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·rcases splitGap53 W (by decide) (21) with s5|s5
         ·linarith only[lev,N,Q,av,cm,K,D,B,ie,high.eq,high.w2,lm,g,y,t,l,s01,s4,s5]
         ·linarith only[lev,F,N,cm,K,D,B,ie,high.eq,high.w5,lm,g,y,t,l,s01,s11,s3,s5]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·rcases step53 i 0 with s6|s6
          ·rcases splitGap53 h.modT (by decide) (5) with s7|s7
           ·linarith only[lev,N,av,cm,K,D,B,high.eq,lm,g,y,t,l,s01,s11,s2,s3,s4,s6,s7]
           ·linarith only[lev,N,av,cm,K,D,B,high.eq,high.w2,lm,g,y,t,l,s11,s2,s4,s6,s7]
          ·linarith only[lev,N,ay,cm,K,D,B,ie,high.eq,lm,g,y,t,l,s01,s2,s3,s4,s5,s6]
         ·rcases splitGap53 W (by decide) (21) with s6|s6
          ·linarith only[lev,N,y3,U,ya,cm,K,D,B,high.w5,lm,g,y,t,l,s01,s11,s3,s5,s6]
          ·linarith only[lev,N,A,cm,K,D,B,high.eq,high.w2,high.w5,g,y,t,l,s01,s11,s3,s4,s6]
       ·rcases splitGap53 W (by decide) (21) with s4|s4
        ·linarith only[lev,N,y3,U,A,uv,cm,D,B,high.w5,lm,g,y,t,l,s01,s11,s32,s4]
        ·rcases step53 e 0 with s5|s5
         ·rcases splitGap53 W (by decide) (22) with s6|s6
          ·linarith only[lev,N,y1,av,R,K,D,B,hg,ie,high.eq,lm,y,t,l,s01,s32,s5,s6]
          ·linarith only[lev,N,I,uv,cm,K,D,B,ie,high.w2,high.w5,g,y,t,l,s01,s11,s32,s6]
         ·linarith only[lev,N,A,uv,cm,K,D,B,high.w2,high.w5,g,y,t,l,s01,s11,s32,s4,s5]
    ·rcases y2 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 W (by decide) (20) with s2|s2
      ·linarith only[lev,N,y3,Q,ut,av,cm,D,B,high.w2,high.w5,g,y,t,l,s01,s02,s03,s2]
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 W (by decide) (21) with s4|s4
        ·linarith only[lev,N,Q,ut,av,cm,D,B,high.w2,high.w5,lm,g,y,t,l,s01,s03,s3,s4]
        ·linarith only[lev,F,N,ut,cm,D,B,high.eq,high.w2,high.w5,g,y,t,l,s0,s01,s03,s1,s4]
       ·linarith only[lev,N,M,ut,av,cm,D,B,high.eq,high.w2,g,y,t,l,s02,s03,s1,s2,s3]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[lev,N,ut,av,cm,D,B,high.eq,high.w2,high.w5,g,y,t,l,s02,s03,s1,s11,s16]
    ·rcases y2 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 W (by decide) (20) with s3|s3
       ·linarith only[lev,N,Q,U,ut,av,cm,D,B,high.w2,high.w5,lm,g,y,t,l,s03,s2,s3]
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·linarith only[lev,F,N,ut,av,cm,D,B,high.eq,high.w2,high.w5,g,y,t,l,s01,s03,s4,s5]
         ·linarith only[lev,F,N,ut,av,cm,D,B,high.eq,lm,g,y,t,l,s03,s1,s3,s4,s5]
        ·rcases splitGap53 W (by decide) (21) with s5|s5
         ·linarith only[lev,N,U,ut,cm,D,B,high.eq,high.w5,lm,y,t,l,s0,s03,s1,s2,s4,s5]
         ·rcases step53 e 0 with s6|s6
          ·linarith only[lev,F,N,ut,cm,D,B,high.w5,lm,g,y,t,l,s0,s01,s03,s1,s5,s6]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s7|s7
           ·linarith only[lev,F,N,ut,ay,cm,D,B,high.w5,lm,g,y,t,l,s0,s03,s1,s5,s6,s7]
           ·rcases step53 a (4) with s8|s8
            ·linarith only[lev,F,N,ut,cm,D,B,high.eq,high.w5,g,y,t,l,s0,s03,s1,s5,s6,s8]
            ·linarith only[lev,N,ut,cm,D,B,ie,high.w5,lm,g,y,t,l,s0,s03,s1,s2,s6,s8]
      ·linarith only[lev,N,U,ut,cm,D,B,high.w2,high.w5,lm,g,y,t,l,s0,s01,s03,s1,s2]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[lev,F,N,U,ut,cm,D,B,high.eq,high.w2,high.w5,g,y,t,l,s03,s1,s11,s15]
    ·linarith only[lev,N,Q,I,ut,av,cm,D,B,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
    ·linarith only[lev,N,I,ut,uv,av,cm,D,B,ie,high.w2,high.w5,lm,g,y,t,l,s03,s04]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases y0 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,F,N,I,A,ut,av,cm,D,J,B,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
     ·linarith only[lev,S,Q,I,V,A,ut,av,cm,D,J,B,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,N,U,A,ut,uv,av,cm,K,D,J,B,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,S,Q,I,V,A,ut,av,cm,D,J,B,high.w2,high.w5,lm,g,y7,eq7,s04]
     ·linarith only[lev,A,ut,uv,av,cm,K,D,J,B,high.w2,high.w5,lm,la,g,y7,eq7,s03,s04]
    ·rcases y0 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,N,I,A,ut,av,cm,K,D,J,B,high.w2,high.w5,lm,g,y,ge8,s0,s01]
     ·linarith only[lev,S,Q,I,V,A,ut,av,cm,D,J,B,high.w2,high.w5,lm,g,y,ge8,s03]
     ·linarith only[lev,F,A,ut,uv,av,cm,K,D,J,B,high.w2,high.w5,lm,la,g,y,ge8,s03]
     ·linarith only[lev,S,Q,I,V,A,ut,av,cm,D,J,B,high.w2,high.w5,lm,g,y,ge8,s04]
     ·linarith only[lev,F,A,ut,uv,av,cm,K,D,J,B,high.w2,high.w5,lm,la,g,y,ge8,s04]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,F,S,Q,V,A,M,av,D,J,B,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,F,S,Q,V,A,M,av,D,B,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases y0 high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·linarith only[lev,F,N,I,A,uv,av,D,J,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s11]
    ·linarith only[lev,F,N,I,A,ut,av,D,J,B,high.eq,high.w2,high.w5,g,cg,y,s0,s11,s13]
    ·rcases y2 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,F,N,U,A,ut,av,D,J,B,high.w2,high.w5,lm,g,cg,y,s0,s13,s2]
     ·have s26:1≤e:=by have:=F;omega
      linarith only[lev,F,N,U,A,ut,D,J,B,high.w2,high.w5,g,cg,y,s0,s13,s2,s21,s25]
    ·linarith only[lev,F,N,I,A,ut,av,D,J,B,ie,high.eq,high.w2,high.w5,g,cg,y,s0,s14]
    ·linarith only[lev,F,N,I,A,ut,D,J,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s13,s14]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,F,S,I,V,A,M,av,D,J,B,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,F,S,Q,V,A,M,uv,av,D,high.eq,high.w2,lm,la,cg,y,s0,s02,s03]
   ·linarith only[lev,F,S,Q,I,A,ut,av,cm,D,J,B,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,F,S,I,V,A,M,uv,av,cm,D,J,B,high.w2,lm,la,lb,cg,y]
theorem rG64y60p2:Rules53 .g 64 ⟨1928790603,1928790603,-1844812226,481256330,1042584353,-1523836443,-361173057,0,43948048,0,27706190,159649042,-514296099,2120,42384236,26244963,30115742⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.pay.floor
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.cz
  have M:=h.q.hv.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,B,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,M,re,B,ue,D,F,K,I,J,ezr,erz,az,ar,t,y,s01]
   ·linarith only[lev,B,A,ue,D,F,rb,K,I,J,ez,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,M,B,ut,ue,D,K,I,J,ezr,erz,az,ar,t,y,s0,s03]
   ·linarith only[lev,re,B,A,ue,D,rb,K,I,J,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,M,re,B,ut,ue,D,K,I,J,ez,ezr,erz,az,t,y,s03]
   ·linarith only[lev,h.q.hi,re,A,un,D,rb,K,I,J,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,h.q.he.2,A,ut,ue,D,rb,K,I,J,ez,ezr,erz,ar,t,y,s03]
  ·linarith only[lev,M,h.q.hv.2,h.q.hr,re,ut,D,F,rb,K,I,J,ezr,erz,az,t,y]
  ·linarith only[lev,re,B,ut,ue,D,F,rb,K,I,J,ezr,erz,az,ar,t,y]
  ·linarith only[lev,h.q.he.2,B,A,uv,av,uk,ue,D,F,K,I,J,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.he.2
  have I:=h.q.hL
  have J:=h.q.ha
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,h.q.hi,M,h.q.hv.2,h.q.hK,J,F,Q,A,uv,h.q.hc,B,N,I,K,hg,her,y,s0]
   ·linarith only[lev,M,J,F,Q,D,A,uv,av,uk,h.q.hc,B,N,I,K,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,M,h.q.hv.2,F,D,A,uv,ue,cm,N,I,ef,her,lf,t,y,x,s0]
    ·linarith only[lev,h.q.hi,M,J,F,Q,D,A,uv,cm,B,N,I,ef,her,t,y,x,s0]
   ·linarith only[lev,M,J,F,Q,D,A,uv,cm,B,N,I,K,ef,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,M,J,F,Q,D,A,uv,cm,B,N,K,ef,gr,her,lf,z2,y2,l]
   ·linarith only[lev,M,J,F,D,A,uv,ue,cm,B,N,I,K,ef,gr,her,lf,z3,y]
  ·linarith only[lev,M,F,Q,D,A,uv,ue,cm,N,I,K,ef,gr,her,lf,t,y]
  ·linarith only[lev,M,J,F,Q,D,A,uv,cm,B,N,I,K,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.ha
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
   ·rcases nu with s0|s0
    ·linarith only[lev,R,J,Q,D,K,B,A,av,ue,I,F,N,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,J,D,K,B,A,uv,ue,I,rb,N,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,I,F,rb,N,hg,hs,xmu,t,l,y,s0]
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,I,F,N,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,cm,rb,N,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,I,F,N,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,R,J,D,re,K,B,A,ue,cm,N,hk,l,x,y,g,s0,s1]
     ·linarith only[lev,J,h.q.hv.1,D,re,K,B,A,ut,ue,cm,N,hs,l,x,y,g,s1]
    ·have s06:1≤e:=by have:=R;omega
     have s07:=hv s0
     linarith only[lev,R,J,D,K,B,ut,uv,ue,cm,N,hs,rv,l,x,y,g,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,J,Q,D,K,B,A,uv,uk,ue,I,F,N,h.q.hL,h.q.hX,hg,hs,hX,y,s0]
   ·linarith only[lev,J,D,K,B,A,uv,ue,I,rb,N,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.q.hX
  have F:=h.pay.floor
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.q.hi
  have M:=h.pay.pole.1
  have N:=h.q.ha
  have Q:=h.b0
  have R:=h.q.hv.2
  have S:=h.q.hc
  have U:=h.q.hp
  have V:=h.mains60
  have W:=h.vCases
  have y0:=h.so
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
   ·linarith only[lev,Q,B,A,M,ut,uv,av,ue,S,I,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,K,Q,B,A,ut,uv,av,ue,S,I,J,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,K,Q,N,B,h.q.hs,A,ut,av,S,I,D,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 U (by decide) (28) with s0|s0
    ·linarith only[lev,K,Q,h.q.hv.1,N,B,A,ut,av,S,I,J,D,hg,high.eq,la,y,t,s0]
    ·linarith only[lev,K,Q,B,y0,A,ut,uv,cm,F,I,J,D,high.eq,lm,la,y,t,s0]
   ·linarith only[lev,Q,B,A,M,ut,uv,av,S,F,I,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 U (by decide) (21) with s0|s0
    ·linarith only[lev,K,Q,h.q.hv.1,B,y0,A,ut,av,S,I,J,hg,high.eq,la,y,t,x,s0]
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,K,Q,y0,A,M,ut,uv,S,I,J,high.eq,lm,la,y,t,x,s0,s3]
       ·rcases V high with ⟨s4,s41⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43,s44⟩|⟨s4,s41,s42,s43,s44⟩
        ·linarith only[lev,K,Q,B,y0,A,av,S,I,J,hg,high.eq,la,y,t,x,s0,s1,s4]
        ·linarith only[lev,K,Q,B,y0,A,ut,S,I,J,hg,high.eq,la,y,t,x,s0,s1,s4]
        ·linarith only[lev,K,Q,B,y0,A,ut,S,I,J,high.eq,la,y,t,x,s0,s1,s4,s42]
        ·linarith only[lev,K,Q,y0,A,ut,uv,av,S,I,J,high.eq,lm,la,y,t,x,s0,s42]
        ·linarith only[lev,K,Q,y0,A,ut,uv,av,S,I,J,high.eq,lm,la,y,t,x,s0,s42]
      ·linarith only[lev,Q,B,y0,A,M,ut,uv,cm,I,J,high.eq,lm,la,y,t,x,s0,s2]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,A,ut,uv,av,S,I,J,hg,high.eq,la,y,t,x,s0,s15]
   ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,Q,N,B,A,av,cm,I,D,high.w2,high.w5,lm,la,g,y,t,l,s01,s1]
     ·rcases splitGap53 U (by decide) (20) with s2|s2
      ·linarith only[lev,R,N,B,A,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s01,s2]
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·linarith only[lev,av,cm,F,I,D,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s3,s4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·rcases step53 i 0 with s6|s6
          ·rcases splitGap53 h.modT (by decide) (5) with s7|s7
           ·rcases step53 a (0) with s8|s8
            ·linarith only[lev,av,cm,I,D,high.eq,lm,g,y,t,l,s01,s11,s2,s4,s6,s7,s8]
            ·linarith only[lev,B,cm,I,D,high.eq,high.w5,lm,g,y,t,l,s01,s11,s3,s6,s7,s8]
           ·rcases step53 a (0) with s8|s8
            ·linarith only[lev,K,av,cm,F,I,D,high.eq,lm,g,y,t,l,s11,s2,s4,s7,s8]
            ·rcases splitGap53 U (by decide) (21) with s9|s9
             ·linarith only[lev,B,cm,F,I,D,high.w5,lm,g,y,t,l,s11,s3,s6,s7,s8,s9]
             ·linarith only[lev,B,A,uv,av,cm,F,I,D,high.w2,high.w5,g,y,t,l,s11,s7,s9]
          ·rcases splitGap53 h.modT (by decide) (5) with s7|s7
           ·linarith only[lev,ay,cm,I,D,ie,high.eq,lm,g,y,t,l,s01,s2,s3,s4,s5,s6,s7]
           ·linarith only[lev,ay,cm,F,I,D,ie,high.eq,lm,g,y,t,l,s11,s2,s3,s5,s6,s7]
         ·rcases splitGap53 U (by decide) (21) with s6|s6
          ·linarith only[lev,R,B,ya,S,F,I,D,hg,high.eq,lm,y,t,l,s01,s11,s3,s5,s6]
          ·linarith only[lev,B,A,uv,av,cm,F,I,D,high.w5,g,y,t,l,s01,s11,s3,s6]
       ·rcases splitGap53 U (by decide) (21) with s4|s4
        ·linarith only[lev,R,B,A,uv,cm,F,I,D,high.w5,lm,y,t,l,s01,s11,s32,s4]
        ·rcases step53 e 0 with s5|s5
         ·linarith only[lev,A,uv,cm,F,I,D,ie,high.w5,g,y,t,l,s01,s11,s32,s4,s5]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
          ·rcases step53 i 0 with s7|s7
           ·linarith only[lev,A,uv,cm,F,I,D,high.eq,high.w5,g,y,t,l,s01,s11,s32,s4,s7]
           ·linarith only[lev,uv,ay,cm,F,I,D,high.eq,high.w5,g,y,t,l,s01,s11,s4,s5,s6,s7]
          ·linarith only[lev,R,B,A,uv,ya,cm,F,I,D,high.w5,lm,g,y,t,l,s01,s11,s6]
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (20) with s2|s2
      ·linarith only[lev,R,N,B,ut,av,cm,I,D,high.eq,g,y,t,l,s01,s02,s03,s2]
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,R,A,ut,av,cm,I,D,high.eq,high.w2,high.w5,g,y,t,l,s02,s03,s3]
       ·linarith only[lev,ut,av,cm,I,D,high.eq,g,y,t,l,s0,s01,s02,s03,s1,s2,s3]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,R,ut,av,cm,I,D,ie,high.eq,high.w2,g,y,t,l,s02,s03,s1,s11]
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 U (by decide) (20) with s3|s3
       ·linarith only[lev,N,B,ut,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s03,s2,s3]
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·linarith only[lev,K,ut,uv,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s03,s4,s5]
         ·linarith only[lev,K,ut,av,cm,I,D,high.eq,lm,g,y,t,l,s03,s1,s3,s4,s5]
        ·rcases splitGap53 U (by decide) (21) with s5|s5
         ·linarith only[lev,B,ut,cm,I,D,high.eq,high.w5,lm,y,t,l,s0,s03,s1,s2,s4,s5]
         ·rcases step53 e 0 with s6|s6
          ·linarith only[lev,K,ut,uv,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s0,s03,s1,s5,s6]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s7|s7
           ·linarith only[lev,K,B,ut,ay,cm,I,D,high.w5,lm,g,y,t,l,s0,s03,s1,s5,s7]
           ·rcases step53 a (4) with s8|s8
            ·linarith only[lev,K,B,ut,cm,I,D,high.eq,high.w5,g,y,t,l,s0,s03,s1,s5,s8]
            ·linarith only[lev,B,ut,uv,cm,I,D,high.w5,lm,g,y,t,l,s0,s03,s1,s2,s5,s8]
      ·linarith only[lev,B,ut,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s0,s01,s03,s1,s2]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,K,B,ut,cm,I,D,high.eq,high.w2,high.w5,g,y,t,l,s03,s1,s11,s15]
    ·linarith only[lev,R,N,B,A,ut,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s03]
    ·linarith only[lev,R,N,B,A,ut,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s03]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,Q,B,A,uv,av,cm,F,I,J,D,high.w2,high.w5,lm,la,g,y7,eq7,s01]
     ·linarith only[lev,R,N,A,M,uv,av,cm,I,J,D,high.eq,high.w2,g,y7,eq7,s02,s03]
     ·linarith only[lev,B,A,ut,uv,av,cm,F,I,J,D,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y7,eq7,s02,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y7,eq7,s02,s03]
    ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,Q,B,A,uv,av,cm,F,I,J,D,high.w2,high.w5,lm,la,g,y,ge8,s01]
     ·linarith only[lev,Q,N,A,M,uv,cm,I,J,D,high.eq,high.w2,high.w5,la,g,y,ge8,s02,s03]
     ·linarith only[lev,B,A,M,ut,av,cm,F,I,J,D,high.w2,high.w5,lm,g,y,ge8,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y,ge8,s02,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y,ge8,s02,s03]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,Q,N,B,A,M,uv,av,F,I,J,D,high.eq,lm,la,g,cg,y,s0]
   ·linarith only[lev,K,Q,B,A,M,ut,av,I,D,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,Q,B,A,uv,av,I,J,D,high.w2,high.w5,lm,la,cg,y,s0,s1,s11,s2]
     ·rcases step53 i 0 with s3|s3
      ·linarith only[lev,N,B,A,av,F,I,J,D,high.eq,lm,g,cg,y,s0,s11,s21,s3]
      ·linarith only[lev,B,A,av,I,J,D,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s11,s21,s3]
    ·linarith only[lev,R,N,A,ut,av,I,J,D,high.eq,high.w2,g,cg,y,s0,s11,s12,s13]
    ·rcases W with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (42) with s3|s3
      ·linarith only[lev,B,ut,av,I,J,D,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s13,s3]
      ·linarith only[lev,K,B,ut,av,I,J,D,high.w5,lm,g,cg,y,s0,s1,s13,s2,s3]
     ·have s26:1≤e:=by have:=K;omega
      linarith only[lev,K,B,ut,I,J,D,high.eq,high.w2,high.w5,g,cg,y,s0,s13,s2,s21,s25]
    ·linarith only[lev,N,B,A,ut,av,I,J,D,high.w2,high.w5,lm,g,cg,y,s0,s12,s13]
    ·linarith only[lev,N,B,A,ut,av,I,J,D,high.w2,high.w5,lm,g,cg,y,s0,s12,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,Q,B,A,ut,uv,av,F,I,J,D,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,Q,N,B,A,M,uv,av,F,I,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
   ·linarith only[lev,K,Q,B,A,M,ut,av,cm,I,J,D,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,Q,N,B,A,M,uv,ue,F,I,J,D,high.w2,high.w5,lm,la,g,cg,y]
theorem rG64y60p3:Rules53 .g 64 ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.bi,D,A,un,yn,F,h.cz,ezr,erz,kz,l,x,y,B]
  ·linarith only[lev,h.q.hi,h.bi,D,A,un,uv,yn,F,h.cz,I,J,ezr,erz,t,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,D,A,un,uv,yn,F,h.cz,I,J,erz,kz,t,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,D,A,un,uv,yn,F,h.cz,I,J,erz,kz,t,y,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.he.2,A,yn,F,h.cz,I,J,ez,ezr,erz,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.so
  have K:=h.cz
  have M:=h.bi
  have N:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,M,N,h.q.hK,B,J,A,un,uv,yn,h.q.hc,K,D,I,hg,her,y,s0]
   ·linarith only[lev,F,h.b0,h.q.ha,B,J,A,un,uv,ue,yn,h.q.hc,K,D,I,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,M,J,A,un,uv,ue,yn,cm,K,D,her,t,y,x,h.oddLimit,s0]
    ·linarith only[lev,F,h.b0,N,h.q.ha,B,J,A,uv,yn,h.q.hc,K,D,hg,her,t,y,x,s0]
   ·linarith only[lev,F,M,B,J,A,un,uv,yn,cm,K,D,I,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,F,M,B,J,A,un,uv,yn,cm,K,D,I,ef,gr,her,y2,l]
   ·linarith only[lev,F,M,B,J,A,un,uv,ue,yn,cm,K,D,I,gr,her,z3,y]
  ·linarith only[lev,F,M,B,J,A,un,uv,ue,yn,cm,K,D,I,ef,gr,her,y]
  ·linarith only[lev,F,M,N,B,J,A,uv,yn,cm,K,D,I,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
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
    ·linarith only[lev,D,F,N,B,I,A,un,uv,yn,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,D,F,B,I,A,un,uv,yn,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,N,B,I,A,uv,ue,yn,K,J,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,D,F,h.q.hv.2,B,I,A,uv,yn,K,J,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,N,B,I,A,uv,ue,yn,cm,J,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,D,F,B,I,A,uv,ue,yn,K,cm,J,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,h.q.hv.2,re,I,A,ut,ue,yn,cm,J,hs,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,D,F,B,I,ut,uv,yn,cm,J,hs,rv,l,x,y,g,s07,s1]
     ·linarith only[lev,D,F,B,I,A,un,uv,yn,cm,J,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,F,N,B,I,A,un,uv,yn,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,F,B,I,A,un,uv,yn,cm,J,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.he.2
  have B:=h.q.hL
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.pay.pole.1
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.bi
  have R:=h.b0
  have S:=h.vCases
  have U:=h.mains60
  have V:=h.q.hp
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
   ·linarith only[lev,R,K,A,N,I,uv,ay,M,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,R,K,A,N,I,uv,ay,M,J,B,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,R,K,A,N,I,uv,ay,M,J,F,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,D,R,K,A,N,I,uv,ay,M,J,B,F,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,R,K,A,N,I,un,uv,ay,M,J,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 V (by decide) (21) with s0|s0
    ·linarith only[lev,R,K,h.q.ha,A,N,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,R,N,I,av,yn,M,J,B,hg,ie,high.eq,la,y,t,x,s0,s1,s3]
       ·rcases U high with ⟨s4,s41⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43,s44⟩|⟨s4,s41,s42,s43,s44⟩
        ·rcases h.uCases with s5|⟨s50,s51,s52,s53,s54⟩
         ·linarith only[lev,R,A,N,yn,M,J,B,hg,high.eq,la,y,t,x,s0,s1,s2,s4,s5]
         ·linarith only[lev,D,R,A,N,uv,ay,M,J,B,hg,high.eq,y,t,x,s0,s1,s4,s52]
        ·rcases splitGap53 V (by decide) (22) with s5|s5
         ·linarith only[lev,R,A,N,ut,yn,M,J,B,hg,high.eq,la,y,t,x,s1,s2,s4,s5]
         ·linarith only[lev,D,R,N,ut,uv,av,yn,M,J,B,high.eq,high.w2,la,y,t,x,s1,s5]
        ·linarith only[lev,D,R,N,ut,av,ay,M,J,B,high.eq,la,y,t,x,s0,s1,s4,s42]
        ·linarith only[lev,D,R,N,ut,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s3,s41]
        ·linarith only[lev,D,R,N,ut,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s3,s41]
      ·rcases U high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩
       ·linarith only[lev,R,N,av,yn,cm,J,B,ie,high.eq,la,g,y,t,x,s0,s1,s2,s3]
       ·linarith only[lev,N,ut,av,yn,cm,J,B,ie,high.eq,la,g,y,t,x,s0,s1,s2,s3]
       ·linarith only[lev,R,A,N,ut,av,yn,cm,J,B,high.eq,la,y,t,x,s0,s1,s2,s32]
       ·linarith only[lev,R,N,ut,uv,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s31]
       ·linarith only[lev,R,N,ut,uv,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s31]
     ·have s16:1≤e:=by have:=D;omega
      rcases splitGap53 V (by decide) (22) with s2|s2
      ·linarith only[lev,R,K,A,I,uv,yn,M,J,B,hg,high.eq,la,y,t,x,s11,s13,s2]
      ·linarith only[lev,D,N,I,un,uv,ay,cm,J,B,ie,high.eq,la,g,y,t,x,s11,s2]
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,D,Q,A,un,uv,ay,cm,J,F,high.eq,high.w2,high.w5,g,y,t,l,s0,s1]
     ·rcases splitGap53 V (by decide) (20) with s2|s2
      ·linarith only[lev,D,Q,A,uv,av,ay,cm,J,F,high.w2,high.w5,lm,g,y,t,l,s0,s2]
      ·linarith only[lev,Q,K,av,ay,cm,J,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s11,s2]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 V (by decide) (20) with s2|s2
      ·linarith only[lev,Q,K,ut,uv,av,yn,cm,J,F,high.eq,high.w2,g,y,t,l,s02,s1,s2]
      ·linarith only[lev,Q,ut,av,yn,cm,J,F,high.eq,high.w2,lm,g,y,t,l,s0,s02,s1,s2]
     ·have s16:1≤e:=by have:=D;omega
      rcases splitGap53 V (by decide) (21) with s2|s2
      ·linarith only[lev,Q,K,ut,av,yn,cm,J,F,high.eq,high.w2,g,y,t,l,s02,s1,s11,s2]
      ·linarith only[lev,D,Q,ut,uv,ay,cm,J,F,high.eq,high.w2,g,y,t,l,s02,s11,s15,s2]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,Q,h.q.ha,A,I,av,yn,cm,J,F,high.eq,high.w2,lm,g,y,t,l,s01,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,A,ut,ay,cm,J,F,high.eq,high.w2,g,y,t,l,s02,s1,s11,s15]
    ·linarith only[lev,D,Q,ut,ay,cm,J,F,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s02]
    ·linarith only[lev,D,Q,ut,ay,cm,J,F,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩
      ·linarith only[lev,D,Q,K,A,uv,ay,cm,J,B,F,high.eq,high.w2,high.w5,g,y7,eq7,s0,s1]
      ·linarith only[lev,Q,K,A,uv,av,ay,cm,J,B,F,high.w2,high.w5,lm,g,y7,eq7,s0,s11]
     ·linarith only[lev,D,Q,A,ut,uv,av,ay,cm,J,B,F,high.eq,high.w2,g,y7,eq7,s0,s02]
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·linarith only[lev,Q,A,ut,uv,av,ay,cm,J,B,F,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·have s16:1≤e:=by have:=D;omega
       linarith only[lev,D,Q,A,ut,ay,cm,J,B,F,high.eq,high.w2,high.w5,g,y7,eq7,s1,s11,s15]
     ·linarith only[lev,D,Q,ut,uv,ay,cm,J,B,F,ie,high.eq,high.w2,high.w5,g,y7,eq7,s0,s02]
     ·linarith only[lev,D,Q,ut,uv,ay,cm,J,B,F,ie,high.eq,high.w2,high.w5,g,y7,eq7,s0,s02]
    ·linarith only[lev,D,Q,A,N,I,un,uv,ay,cm,J,B,F,high.eq,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,R,K,A,N,I,uv,ay,J,B,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,R,K,A,N,I,uv,ay,J,F,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,D,A,N,uv,ay,J,B,F,high.eq,high.w2,lm,la,g,cg,y,s0,s1,s2]
     ·linarith only[lev,Q,K,A,av,yn,J,B,F,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s21]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,D,Q,ut,av,yn,J,B,F,high.eq,high.w2,high.w5,g,cg,y,s0,s1,s12,s2]
     ·have s26:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,A,ut,ay,J,B,F,high.eq,high.w2,g,cg,y,s0,s12,s2,s21,s25]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,Q,A,ut,av,yn,J,B,F,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s2]
     ·have s26:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,A,ut,ay,J,B,F,high.eq,high.w2,high.w5,g,cg,y,s0,s2,s21,s25]
    ·linarith only[lev,D,Q,ut,ay,J,B,F,ie,high.eq,high.w2,lm,g,cg,y,s0,s1,s11,s12]
    ·linarith only[lev,D,Q,ut,ay,J,B,F,ie,high.eq,high.w2,lm,g,cg,y,s0,s1,s11,s12]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,R,K,A,N,I,uv,ay,J,B,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,Q,A,N,ut,uv,av,ay,cm,J,high.eq,high.w2,la,g,y,s0,s02,s03]
   ·linarith only[lev,D,Q,A,N,I,uv,ay,cm,J,B,F,high.eq,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,R,A,N,I,uv,ue,ay,J,B,F,high.eq,hw,high.w2,la,g,cg,y]

private theorem yz64_psi {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .psi) H t z L xT yW):
  (t=0 → 0≤yW) ∧
  (4*t=H → -3*H≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → 4*H+24*(t)≤yW):=by
 simp only[Zero,TSpec62,psiSpec] at w
 omega
private theorem yf64_psi {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .psi).low*H+(TSpec62 .psi).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H+4*(t)≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,psiSpec] at w
 omega
private theorem yn64_psi {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .psi) G H a r w i L xT yW):
  (G=H → 6*H-12*(r+i)≤yW) ∧
  (2*H≤G → 8*G-14*(r+i)-2*H≤yW):=by
 obtain ⟨M,choice,_,_,_,rest,one⟩:=f
 simp only[TSpec62,psiSpec] at rest one
 constructor
 ·intro eq
  specialize one eq
  omega
 intro lo
 specialize rest (by omega)
 omega
private theorem ym64_psi {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .psi) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → -4*H≤yW) ∧
  (4*t=4*H → -2*H≤yW) ∧
  (4*t=5*H → 0≤yW) ∧
  (4*t=6*H → -3*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,psiSpec] at w
 omega
private theorem yz64_aux {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .aux) H t z L xT yW):
  (t=0 → -6*z≤yW) ∧
  (4*t=H → -4*H-2*z≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → -2*H+8*(t)-2*z≤yW):=by
 simp only[Zero,TSpec62,auxSpec] at w
 omega
private theorem yf64_aux {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .aux).low*H+(TSpec62 .aux).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,auxSpec] at w
 omega
private theorem yn64_aux {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .aux) G H a r w i L xT yW):
  (G=H → 15*H-24*(r+i)≤yW) ∧
  (2*H≤G → 8*G-14*(r+i)-4*H≤yW):=by
 obtain ⟨M,choice,_,_,_,rest,one⟩:=f
 simp only[TSpec62,auxSpec] at rest one
 constructor
 ·intro eq
  specialize one eq
  omega
 intro lo
 specialize rest (by omega)
 omega
private theorem ym64_aux {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .aux) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → 0≤yW) ∧
  (4*t=4*H → 3*H≤yW) ∧
  (4*t=5*H → -2*H≤yW) ∧
  (4*t=6*H → -6*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,auxSpec] at w
 omega
private theorem ym64_skip {H t L xT yW:ℤ} (hh:16≤H) (w:Main (TSpec62 .skip) H t L xT yW)
  (eq:4*t=6*H):False:=by
 norm_num[Main,TSpec62,skipSpec] at w
 omega
