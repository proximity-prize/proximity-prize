import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rG128y60p0:Rules53 .g 128 ⟨1430718002,1418070731,-1331662267,336617318,763382922,-456230674,-225754711,0,33392610,0,20000000,161645718,-418381178,2120,41122699,28120528,18836770⟩:=by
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
  have N:=h.q.hr
  have Q:=h.bi
  have R:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.so,B,A,ur,ue,yn,D,M,ezr,erz,kz,l,x,y,K]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,Q,N,J,B,ur,D,h.pay.floor,M,F,I,ezr,erz,az,ar,t,y,s01]
   ·linarith only[lev,Q,N,J,B,A,ur,D,rb,M,F,I,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,Q,R,N,J,B,ut,D,M,F,I,ezr,erz,az,ar,t,y,s03]
   ·linarith only[lev,Q,N,J,A,ur,yn,D,rb,M,F,I,ezr,erz,ar,t,y,K,s03]
   ·linarith only[lev,Q,R,N,J,B,ut,D,M,F,I,ezr,erz,az,ar,t,y,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,Q,R,J,A,uv,D,rb,M,F,I,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,Q,N,J,B,ur,D,M,F,I,ezr,erz,az,ar,t,y,s03,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,h.q.hi,Q,h.q.he.2,A,ue,D,M,F,I,ezr,erz,ar,t,y,s03,s1,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,h.q.hi,Q,A,uv,ay,D,M,F,I,ezr,erz,t,y,K,s03,s1,s21,s27]
   ·linarith only[lev,Q,R,J,A,un,ay,D,rb,M,F,I,ezr,erz,ar,t,y,K,s03]
  ·linarith only[lev,Q,R,N,B,ut,D,rb,M,F,I,ez,ezr,erz,az,ar,t,y]
  ·linarith only[lev,Q,N,J,B,A,ur,yn,D,rb,M,F,I,erz,az,ar,t,y,K]
  ·linarith only[lev,h.q.he.2,h.so,B,A,uv,uk,ue,D,h.pay.floor,M,F,I,kz,kwz,az,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.pay.pos
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,h.q.hi,M,h.q.hv.2,h.q.hK,I,D,h.so,A,uv,h.q.hc,B,N,J,K,hg,her,y,s0]
   ·linarith only[lev,M,I,D,h.so,F,A,uv,av,uk,h.q.hc,B,N,J,K,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only[lev,h.q.hi,M,D,h.so,F,A,uv,av,cm,B,N,J,ef,gr,her,t,y,x]
   ·linarith only[lev,h.q.hi,M,I,D,A,uv,av,cm,B,N,J,K,ef,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,M,I,D,F,A,uv,ue,cm,B,N,K,ef,gr,her,lf,z2,y2,l]
   ·linarith only[lev,M,I,D,F,A,uv,ue,cm,B,N,J,K,ef,gr,her,lf,z3,y]
  ·linarith only[lev,M,I,D,F,A,uv,ue,cm,B,N,J,K,ef,gr,her,lf,t,y]
  ·linarith only[lev,M,I,D,F,A,uv,ue,cm,B,N,J,K,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.hi
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,J,R,D,K,B,A,uv,uk,ue,I,F,N,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,J,D,K,B,A,uv,ue,I,rb,N,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,R,D,K,B,A,uv,ue,I,F,rb,N,hs,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,J,D,K,B,A,uv,ue,I,rb,N,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,R,D,K,B,A,uv,ue,cm,rb,N,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,J,R,D,K,B,A,uv,ue,I,F,N,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,Q,J,K,B,A,uv,ur,ue,cm,N,hs,rv,l,x,y,g,s1]
     ·have s16:1≤e:=by have:=Q;omega
      have s17:=hv s1
      linarith only[lev,Q,J,D,K,B,A,uv,ue,cm,N,hs,rv,l,x,y,g,s17]
    ·linarith only[lev,Q,J,K,B,uv,uk,ue,cm,rb,N,hs,rv,l,x,y,g,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,J,R,D,K,B,A,uv,uk,ue,I,cm,F,N,hs,hL,hX,g,y,s0]
   ·linarith only[lev,J,D,K,B,A,uv,ue,I,rb,N,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.hX
  have D:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.cz
  have K:=h.pay.floor
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.bi
  have U:=h.q.hp
  have V:=h.so
  have W:=h.q.hv.1
  have y0:=h.vCases
  have y1:=h.q.hv.2
  have y2:=h.mains60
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
   ·linarith only[lev,N,A,D,ut,uv,av,ue,R,J,hg,high.eq,lm,la,lb,y,t,l,x]
   ·linarith only[lev,N,Q,I,A,D,ut,av,ue,R,K,J,F,hg,high.eq,la,y,t,x]
   ·linarith only[lev,N,Q,I,A,D,ut,av,R,K,J,B,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 U (by decide) (56) with s0|s0
    ·linarith only[lev,N,W,Q,I,V,A,ut,av,R,J,F,B,hg,high.eq,la,y,t,s0]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases y2 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[lev,N,W,Q,V,A,av,R,J,F,B,hg,high.eq,la,y,t,s2,s4,s5]
         ·linarith only[lev,M,N,V,A,av,cm,J,F,B,high.eq,la,y,t,s1,s2,s21,s4,s5]
        ·rcases step53 i 0 with s5|s5
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[lev,N,W,Q,I,A,av,R,J,F,B,hg,high.eq,la,y,t,s2,s5,s6]
          ·linarith only[lev,M,N,V,A,av,cm,J,F,B,high.eq,la,y,t,s1,s2,s21,s3,s6]
         ·rcases splitGap53 h.modT (by decide) (0) with s6|s6
          ·linarith only[lev,N,I,V,A,av,cm,J,F,B,high.eq,y,t,s0,s1,s2,s3,s5,s6]
          ·linarith only[lev,N,Q,V,A,uv,av,R,J,F,B,high.eq,la,y,t,s0,s1,s5,s6]
       ·linarith only[lev,M,N,W,I,V,A,ut,av,R,J,F,B,hg,high.eq,y,t,s0,s32]
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 U (by decide) (57) with s4|s4
        ·linarith only[lev,N,W,Q,V,A,ut,av,R,J,F,B,hg,high.eq,la,y,t,s3,s4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·linarith only[lev,M,N,V,A,ut,ay,cm,J,F,B,ie,high.eq,g,y,t,s1,s2,s4,s5]
         ·linarith only[lev,M,N,V,A,ut,av,ya,cm,J,F,B,high.eq,y,t,s1,s2,s3,s4,s5]
       ·rcases step53 i 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[lev,N,W,Q,I,A,ut,av,R,J,F,B,hg,high.eq,la,y,t,s4,s5]
         ·linarith only[lev,M,N,V,A,ut,av,cm,J,F,B,high.eq,la,g,y,t,s1,s3,s5]
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,V,A,ut,av,cm,J,F,B,high.eq,la,g,y,t,s0,s1,s3,s4,s5]
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[lev,N,W,y1,I,V,A,ut,R,J,F,B,hg,high.eq,y,t,s2,s5,s6]
          ·linarith only[lev,N,V,A,D,ut,uv,R,J,F,B,high.eq,lm,la,y,t,s4,s5,s6]
      ·linarith only[lev,M,N,V,A,ut,uv,av,R,J,F,B,high.eq,la,y,t,s0,s22,s23]
      ·linarith only[lev,M,N,Q,V,A,D,uv,av,R,J,F,B,high.eq,la,y,t,s0,s21]
      ·linarith only[lev,M,N,V,A,ut,uv,av,R,J,F,B,high.eq,la,y,t,s0,s21,s24]
     ·have s16:1≤e:=by have:=M;omega
      rcases splitGap53 U (by decide) (57) with s2|s2
      ·linarith only[lev,M,N,I,A,ut,av,R,J,F,B,hg,high.eq,la,y,t,s11,s13,s2]
      ·linarith only[lev,M,S,V,A,D,uv,cm,J,F,B,ie,high.eq,g,y,t,s11,s16,s2]
   ·linarith only[lev,N,I,A,D,ut,uv,av,R,K,J,hg,high.eq,lm,la,y,t,l,x]
   ·rcases y0 with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 h.modT (by decide) (12) with s1|s1
     ·rcases splitGap53 h.modT (by decide) (2) with s2|s2
      ·rcases splitGap53 U (by decide) (44) with s3|s3
       ·linarith only[lev,M,N,W,Q,I,A,ut,av,R,J,F,hg,high.eq,la,y,t,x,s3]
       ·linarith only[lev,M,N,V,A,D,uv,av,R,J,F,high.eq,high.w2,la,y,t,x,s0,s3]
      ·linarith only[lev,N,Q,I,A,av,R,K,J,F,hg,high.eq,high.w2,lm,la,y,t,x,s2]
     ·linarith only[lev,N,Q,I,A,uv,ue,R,cm,K,J,F,high.eq,high.w2,lm,la,y,x,s1]
    ·have s06:1≤e:=by have:=M;omega
     linarith only[lev,M,N,I,A,ut,av,R,J,F,hg,high.eq,lm,la,y,t,x,s01,s03]
   ·rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[lev,S,Q,I,A,av,cm,K,J,B,high.w2,high.w5,lm,la,g,y,t,l,s01]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,M,S,D,ut,av,cm,J,B,high.eq,high.w2,lm,g,y,t,l,s02,s03,s1]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[lev,S,ut,av,cm,J,B,high.eq,high.w2,high.w5,g,y,t,l,s02,s03,s1,s11,s16]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (42) with s2|s2
      ·linarith only[lev,S,I,D,ut,av,cm,J,B,high.eq,high.w2,high.w5,lm,g,y,t,l,s03,s2]
      ·linarith only[lev,M,S,I,ut,av,cm,J,B,high.w5,lm,g,y,t,l,s0,s03,s1,s2]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[lev,M,S,I,ut,cm,J,B,high.eq,high.w2,high.w5,g,y,t,l,s03,s1,s11,s15]
    ·linarith only[lev,S,Q,A,ut,av,cm,J,B,high.w2,high.w5,lm,la,g,y,t,l,s03,s04]
    ·linarith only[lev,Q,A,ut,av,cm,K,J,B,high.w2,high.w5,lm,la,g,y,t,l,s03,s04]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,N,I,A,uv,av,cm,K,J,F,B,high.w2,high.w5,lm,la,g,y7,eq7,s01]
     ·linarith only[lev,N,A,D,ut,uv,av,cm,J,F,B,high.w2,high.w5,la,g,y7,eq7,s02,s03]
     ·linarith only[lev,S,I,A,D,ut,av,cm,K,J,F,B,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,N,Q,A,ut,av,cm,J,F,B,high.w2,high.w5,lm,la,g,y7,eq7,s02,s04]
     ·linarith only[lev,Q,A,ut,av,cm,K,J,F,B,high.w2,high.w5,lm,la,g,y7,eq7,s03,s04]
    ·linarith only[lev,S,y1,Q,I,A,ut,av,cm,K,J,F,B,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,I,A,ut,uv,av,J,F,B,high.eq,lm,la,g,cg,y,s0,s01,s1]
    ·linarith only[lev,N,I,A,ut,uv,av,J,B,high.eq,lm,la,g,cg,y,s0,s01,s1,s12]
    ·linarith only[lev,S,y1,I,uv,av,K,J,F,B,high.eq,high.w2,high.w5,lm,g,cg,y,s01,s1]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,Q,A,D,ut,av,J,F,B,high.eq,lm,la,g,cg,y,s02,s03,s1]
    ·linarith only[lev,N,A,D,ut,av,J,B,high.eq,high.w2,lm,la,g,cg,y,s02,s03,s1,s12]
    ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·rcases splitGap53 U (by decide) (85) with s4|s4
       ·linarith only[lev,S,Q,ut,av,J,F,B,high.w2,high.w5,lm,g,cg,y,s01,s03,s1,s3,s4]
       ·linarith only[lev,M,S,ut,J,F,B,high.eq,high.w2,high.w5,g,cg,y,s0,s01,s03,s1,s2,s4]
      ·rcases splitGap53 U (by decide) (84) with s4|s4
       ·linarith only[lev,S,y1,Q,ut,av,J,F,B,high.w2,high.w5,g,cg,y,s01,s02,s03,s1,s4]
       ·linarith only[lev,S,D,ut,av,J,F,B,high.eq,high.w2,g,cg,y,s02,s03,s1,s2,s3,s4]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[lev,S,ut,av,J,F,B,high.eq,high.w2,high.w5,g,cg,y,s02,s03,s1,s2,s21,s26]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,Q,I,A,D,uv,av,K,J,F,B,high.eq,lm,la,g,cg,y,s1]
    ·linarith only[lev,N,I,A,D,uv,av,K,J,B,high.eq,high.w2,lm,la,g,cg,y,s1,s12]
    ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (84) with s3|s3
      ·linarith only[lev,S,y1,Q,I,ut,av,J,F,B,high.w2,high.w5,lm,g,cg,y,s03,s1,s3]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,M,S,ut,J,F,B,high.w2,high.w5,lm,g,cg,y,s0,s01,s03,s1,s2,s4]
       ·rcases step53 a (0) with s5|s5
        ·linarith only[lev,M,S,ut,av,J,F,B,high.eq,lm,g,cg,y,s03,s1,s2,s3,s4,s5]
        ·rcases splitGap53 U (by decide) (85) with s6|s6
         ·linarith only[lev,S,I,ut,J,F,B,high.eq,lm,g,cg,y,s0,s01,s03,s1,s2,s5,s6]
         ·linarith only[lev,M,S,ut,J,F,B,high.w2,high.w5,lm,g,cg,y,s0,s03,s1,s2,s4,s6]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[lev,M,S,I,ut,J,F,B,high.eq,high.w2,high.w5,g,cg,y,s03,s1,s2,s21,s25]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,A,D,ut,uv,av,J,F,B,high.eq,lm,la,g,cg,y,s03,s04,s1]
    ·linarith only[lev,N,A,D,ut,av,J,B,high.eq,high.w2,lm,la,g,cg,y,s03,s04,s1,s12]
    ·linarith only[lev,S,Q,A,ut,av,J,F,B,ie,high.w2,high.w5,lm,g,cg,y,s03,s04,s1]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,N,A,D,ut,uv,av,K,J,F,B,high.eq,lm,la,g,cg,y,s03,s1]
    ·linarith only[lev,M,N,A,D,ut,av,J,B,high.eq,high.w2,lm,la,g,cg,y,s03,s1,s12]
    ·linarith only[lev,S,Q,A,ut,av,J,F,B,ie,high.w2,high.w5,lm,g,cg,y,s03,s04,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,N,I,A,D,ut,uv,av,K,J,F,B,high.eq,lm,la,g,cg,y,s0]
   ·linarith only[lev,N,Q,I,A,D,uv,ue,K,J,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
   ·linarith only[lev,N,I,A,D,ut,av,cm,K,J,F,B,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,Q,I,A,D,uv,ue,K,J,F,B,high.w2,high.w5,lm,la,g,cg,y]
theorem rG128y60p1:Rules53 .g 128 ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,D,h.q.hs,h.so,A,ue,yn,F,K,erz,kz,kwz,l,x,y,B]
  ·linarith only[lev,D,h.bi,h.q.hv.1,h.q.he.1,A,ur,yn,F,K,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,D,h.bi,h.q.he.1,h.so,A,ur,yn,F,K,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,D,h.bi,h.so,A,ur,ue,yn,ay,F,K,I,J,erz,az,t,y,B]
  ·linarith only[lev,D,h.q.he.2,h.so,A,uv,uk,ue,F,K,I,J,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hL
  have F:=h.q.he.2
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  have M:=h.q.hv.1
  have N:=h.q.hc
  have Q:=h.q.ha
  have R:=h.q.hX
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,B,h.bi,h.q.hK,F,I,A,un,uv,N,J,D,R,hg,her,y,s0]
   ·linarith only[lev,B,K,M,Q,F,I,ut,av,uk,N,J,D,R,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,B,K,I,A,un,uv,ue,yn,cm,J,D,ef,her,y,x,h.oddLimit,s0]
    ·rcases splitGap53 h.q.hp (by decide) (69) with s1|s1
     ·linarith only[lev,B,K,M,Q,F,I,ut,av,N,J,D,hg,t,y,x,s0,s1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases h.bucket hg with s3|⟨s3,s31⟩|⟨s3,s31⟩|⟨s3,s31⟩
       ·rcases step53 e 0 with s4|s4
        ·linarith only[lev,B,K,M,Q,I,ut,av,N,J,D,hg,t,y,x,s0,s1,s4]
        ·rcases h.fix with s5|⟨s5,s51,s52⟩
         ·rcases step53 w (115) with s6|s6
          ·linarith only[lev,B,h.bi,Q,I,A,av,N,J,D,t,y,x,s0,s1,s2,s4,s6]
          ·linarith only[lev,B,K,M,F,I,ut,cm,J,D,t,y,x,s1,s3,s5,s6]
         ·rcases h.uCases with s6|⟨s60,s61,s62,s63,s64⟩
          ·rcases splitGap53 h.modT (by decide) (0) with s7|s7
           ·linarith only[lev,B,K,F,I,av,cm,J,D,t,y,x,s0,s1,s3,s5,s6,s7]
           ·rcases step53 a (0) with s8|s8
            ·rcases step53 w (115) with s9|s9
             ·linarith only[lev,B,h.bi,Q,I,av,N,J,D,t,y,x,s0,s1,s2,s4,s7,s9]
             ·linarith only[lev,B,K,M,F,I,cm,J,D,t,y,x,s1,s3,s6,s7,s9]
            ·rcases splitGap53 h.q.hp (by decide) (70) with s9|s9
             ·linarith only[lev,B,K,M,F,I,N,J,D,hg,t,y,x,s0,s6,s7,s8,s9]
             ·linarith only[lev,B,K,F,I,av,cm,J,D,ef,t,y,x,s0,s3,s7,s8,s9]
          ·linarith only[lev,B,K,M,F,I,ut,av,N,J,D,hg,t,y,x,s0,s1,s62]
       ·linarith only[lev,B,K,Q,I,A,uv,J,D,ef,gr,her,y,x,s0,s1,s2,s3,s31]
       ·linarith only[lev,B,K,Q,I,A,uv,J,D,ef,gr,her,y,x,s0,s1,s2,s3,s31]
       ·linarith only[lev,B,K,Q,I,A,uv,ue,J,D,ef,gr,her,y,x,s0,s1,s2,s31]
      ·have s26:1≤e:=by have:=B;omega
       linarith only[lev,B,K,F,I,ut,av,N,J,D,hg,t,y,x,s0,s1,s21,s23]
   ·linarith only[lev,B,K,F,I,A,un,uv,cm,J,D,R,ef,gr,her,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,B,K,F,I,A,un,uv,cm,J,D,R,ef,gr,her,y2,l]
   ·linarith only[lev,B,K,F,I,A,un,uv,ue,cm,J,D,R,gr,her,z3,y]
  ·linarith only[lev,B,K,F,I,A,un,uv,ue,cm,J,D,R,ef,gr,her,y]
  ·linarith only[lev,B,K,h.q.hv.2,F,I,A,uv,cm,J,D,R,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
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
    ·linarith only[lev,D,I,N,B,J,A,uv,uk,ue,F,K,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,D,I,B,J,A,uv,ue,F,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,I,N,B,J,A,uv,ue,F,K,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,D,I,B,J,A,uv,ue,F,K,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,I,N,B,re,J,A,ue,cm,K,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hs,rv,lmu,xmu,t,y,g,s0]
   ·linarith only[lev,D,I,J,A,un,ue,yn,cm,K,hs,rv,hL,l,x,y,g,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,I,h.q.hK,N,B,J,A,uv,F,K,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,I,B,J,A,uv,ue,F,K,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.hi
  have B:=h.q.hX
  have D:=h.q.hL
  have F:=h.q.he.2
  have I:=h.cz
  have J:=h.b0
  have K:=h.bi
  have M:=h.so
  have N:=h.q.hv.1
  have Q:=h.q.hc
  have R:=h.q.ha
  have S:=h.pay.pole.1
  have U:=h.q.hp
  have V:=h.vCases
  have W:=h.mains60
  have y0:=h.q.hs
  have y1:=h.uCases
  have y2:=h.modT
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
   ·linarith only[lev,A,J,F,ut,uv,uk,ue,Q,I,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,J,N,F,M,um,ut,av,Q,I,D,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,A,J,F,y0,um,ut,av,Q,I,B,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 U (by decide) (56) with s0|s0
    ·linarith only[lev,J,N,R,F,M,ut,av,Q,I,D,B,hg,high.eq,la,y,t,s0]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases W high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
      ·rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[lev,J,N,R,M,av,Q,I,D,B,hg,high.eq,la,y,t,s2,s4,s5]
         ·linarith only[lev,A,J,M,av,cm,I,D,B,ie,high.eq,g,y,t,s1,s2,s3,s5]
        ·rcases step53 i 0 with s5|s5
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[lev,J,N,R,F,av,Q,I,D,B,hg,high.eq,la,y,t,s2,s5,s6]
          ·linarith only[lev,A,J,M,av,cm,I,D,B,high.eq,la,g,y,t,s1,s2,s4,s6]
         ·rcases splitGap53 y2 (by decide) (0) with s6|s6
          ·linarith only[lev,J,M,av,cm,I,D,B,high.eq,la,g,y,t,s0,s2,s3,s5,s6]
          ·rcases step53 a (0) with s7|s7
           ·linarith only[lev,J,M,cm,I,D,B,high.eq,g,y,t,s0,s1,s3,s4,s5,s6,s7]
           ·rcases splitGap53 U (by decide) (57) with s8|s8
            ·linarith only[lev,J,N,F,M,Q,I,D,B,hg,high.eq,y,t,s3,s5,s6,s7,s8]
            ·linarith only[lev,J,y0,M,uv,av,cm,I,D,B,high.eq,la,y,t,s3,s5,s6,s8]
       ·linarith only[lev,A,J,N,F,M,ut,av,Q,I,D,B,hg,high.eq,y,t,s0,s32]
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 U (by decide) (57) with s4|s4
        ·linarith only[lev,J,N,R,M,ut,av,Q,I,D,B,hg,high.eq,la,y,t,s3,s4]
        ·linarith only[lev,A,J,M,ut,av,cm,I,D,B,ie,high.eq,g,y,t,s1,s2,s4]
       ·rcases step53 i 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[lev,J,N,R,F,ut,av,Q,I,D,B,hg,high.eq,la,y,t,s4,s5]
         ·linarith only[lev,A,J,M,ut,av,cm,I,D,B,high.eq,la,g,y,t,s1,s3,s5]
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,J,M,ut,av,cm,I,D,B,high.eq,g,y,t,s0,s1,s3,s4,s5]
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[lev,J,N,F,M,ut,Q,I,D,B,hg,high.eq,y,t,s2,s4,s5,s6]
          ·linarith only[lev,J,y0,M,um,ut,uv,av,cm,I,D,B,high.eq,la,y,t,s4,s6]
      ·linarith only[lev,A,J,y0,M,um,ut,av,cm,I,D,B,high.eq,la,y,t,s0,s22]
      ·linarith only[lev,A,J,y0,M,um,ut,av,cm,I,D,B,high.eq,la,y,t,s0,s21]
      ·linarith only[lev,A,J,y0,M,um,ut,av,cm,I,D,B,high.eq,la,y,t,s0,s21]
     ·have s16:1≤e:=by have:=A;omega
      rcases splitGap53 U (by decide) (57) with s2|s2
      ·linarith only[lev,A,J,F,ut,av,Q,I,D,B,hg,high.eq,la,y,t,s11,s13,s2]
      ·linarith only[lev,A,J,M,S,ut,uv,av,cm,I,D,B,high.eq,g,y,t,s16,s2]
   ·linarith only[lev,A,J,N,F,M,um,ut,Q,I,hg,high.eq,lm,la,y,t,l,x]
   ·rcases V with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 y2 (by decide) (12) with s1|s1
     ·rcases splitGap53 y2 (by decide) (2) with s2|s2
      ·rcases splitGap53 U (by decide) (44) with s3|s3
       ·linarith only[lev,A,J,N,F,M,ut,av,Q,I,D,hg,high.eq,la,y,t,x,s3]
       ·linarith only[lev,A,J,M,um,ut,uv,av,cm,I,D,high.eq,lm,la,y,t,x,s3]
      ·linarith only[lev,A,J,N,F,M,um,av,Q,I,D,hg,high.eq,la,y,t,x,s2]
     ·linarith only[lev,J,N,F,M,um,av,Q,I,D,hg,high.eq,lm,la,y,t,x,s1]
    ·have s06:1≤e:=by have:=A;omega
     linarith only[lev,A,J,F,ut,av,Q,I,D,hg,high.eq,lm,la,y,t,x,s03,s05]
   ·rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,A,K,F,uv,av,cm,I,B,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·rcases splitGap53 U (by decide) (42) with s2|s2
      ·linarith only[lev,A,K,R,F,av,cm,I,B,high.w2,high.w5,lm,g,y,t,l,s0,s2]
      ·rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩
       ·linarith only[lev,A,K,cm,I,B,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s11,s2,s3]
       ·linarith only[lev,A,K,h.q.he.1,uv,cm,I,B,high.eq,high.w5,lm,g,y,t,l,s0,s11,s32]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 e 0 with s2|s2
      ·rcases splitGap53 U (by decide) (42) with s3|s3
       ·linarith only[lev,A,K,R,ut,av,cm,I,B,high.w2,high.w5,lm,g,y,t,l,s02,s3]
       ·linarith only[lev,A,K,ut,cm,I,B,high.eq,high.w2,g,y,t,l,s0,s01,s02,s1,s3]
      ·linarith only[lev,A,K,R,S,av,cm,I,B,high.eq,high.w2,g,y,t,l,s02,s1,s2]
     ·have s16:1≤e:=by have:=A;omega
      linarith only[lev,A,K,ut,av,cm,I,B,high.eq,high.w2,high.w5,g,y,t,l,s02,s11,s16]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (42) with s2|s2
      ·linarith only[lev,A,K,R,F,S,av,Q,cm,I,B,high.w2,high.w5,lm,y,t,l,s2]
      ·linarith only[lev,A,K,ut,cm,I,B,high.w2,high.w5,g,y,t,l,s0,s01,s1,s2]
     ·have s16:1≤e:=by have:=A;omega
      linarith only[lev,A,K,F,ut,cm,I,B,high.eq,high.w2,high.w5,g,y,t,l,s1,s11,s15]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,A,K,ut,cm,I,B,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1]
     ·have s16:1≤e:=by have:=A;omega
      linarith only[lev,A,K,ut,cm,I,B,high.w2,high.w5,g,y,t,l,s02,s1,s15,s16]
    ·rcases V with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,A,K,ut,cm,I,B,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1]
     ·have s16:1≤e:=by have:=A;omega
      linarith only[lev,A,K,ut,cm,I,B,high.w2,high.w5,g,y,t,l,s02,s1,s15,s16]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩
      ·linarith only[lev,A,K,F,uv,av,cm,I,D,B,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·linarith only[lev,A,K,R,F,av,cm,I,D,B,high.eq,high.w5,lm,g,y7,eq7,s0,s11]
     ·linarith only[lev,A,K,R,S,uv,av,cm,I,D,B,high.w2,high.w5,la,g,y7,eq7,s02]
     ·linarith only[lev,A,K,F,ut,av,cm,I,D,B,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·linarith only[lev,A,K,ut,uv,av,cm,I,D,B,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
     ·linarith only[lev,A,K,ut,uv,av,cm,I,D,B,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
    ·linarith only[lev,A,K,R,F,S,uv,cm,I,D,B,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases W high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,A,J,F,um,ut,uv,av,I,D,B,high.eq,lm,la,g,cg,y,s1]
    ·linarith only[lev,A,J,F,um,ut,uv,av,I,B,high.eq,lm,la,g,cg,y,s1,s12]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,A,K,F,uv,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s2]
     ·rcases splitGap53 U (by decide) (84) with s3|s3
      ·linarith only[lev,A,K,R,F,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s3]
      ·rcases step53 e 0 with s4|s4
       ·rcases splitGap53 U (by decide) (85) with s5|s5
        ·linarith only[lev,A,K,R,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s4,s5]
        ·linarith only[lev,A,K,av,I,D,B,ie,high.eq,high.w5,lm,g,cg,y,s0,s1,s21,s5]
       ·rcases y1 with s5|⟨s50,s51,s52,s53,s54⟩
        ·rcases splitGap53 y2 (by decide) (0) with s6|s6
         ·linarith only[lev,A,K,F,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s21,s6]
         ·rcases step53 a (0) with s7|s7
          ·linarith only[lev,A,K,av,I,D,B,high.eq,lm,g,cg,y,s1,s21,s3,s4,s6,s7]
          ·linarith only[lev,A,K,F,I,D,B,high.eq,high.w5,lm,g,cg,y,s1,s21,s5,s6,s7]
        ·linarith only[lev,A,K,F,uv,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s1,s21,s52]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,A,J,M,um,ut,av,I,D,B,high.eq,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,A,J,M,ut,uv,av,I,B,high.eq,lm,la,g,cg,y,s02,s1,s12]
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·rcases splitGap53 U (by decide) (85) with s4|s4
       ·linarith only[lev,A,K,R,ut,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s1,s3,s4]
       ·linarith only[lev,A,K,ut,I,D,B,high.eq,high.w2,high.w5,g,cg,y,s0,s01,s1,s2,s4]
      ·linarith only[lev,A,K,R,S,av,I,D,B,high.eq,high.w2,g,cg,y,s02,s1,s2,s3]
     ·have s26:1≤e:=by have:=A;omega
      linarith only[lev,A,K,ut,av,I,D,B,high.eq,high.w2,high.w5,g,cg,y,s02,s1,s21,s26]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,A,J,F,um,ut,uv,av,I,D,B,high.eq,lm,la,g,cg,y,s1]
    ·linarith only[lev,A,J,F,um,ut,uv,av,I,B,high.eq,lm,la,g,cg,y,s1,s12]
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (84) with s3|s3
      ·linarith only[lev,A,K,R,F,S,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s1,s3]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,A,K,ut,av,I,D,B,high.w2,high.w5,lm,g,cg,y,s0,s01,s1,s4]
       ·rcases step53 a (0) with s5|s5
        ·linarith only[lev,A,K,ut,av,I,D,B,high.eq,lm,g,cg,y,s1,s2,s3,s4,s5]
        ·linarith only[lev,A,K,F,ut,I,D,B,high.eq,high.w5,lm,g,cg,y,s0,s1,s2,s5]
     ·have s26:1≤e:=by have:=A;omega
      linarith only[lev,A,K,F,ut,I,D,B,high.eq,high.w2,high.w5,g,cg,y,s1,s2,s21,s25]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,A,J,M,ut,uv,av,I,D,B,high.eq,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,A,J,M,ut,uv,av,I,B,high.eq,lm,la,g,cg,y,s02,s1,s12]
    ·linarith only[lev,A,K,ut,I,D,B,ie,high.eq,high.w2,lm,g,cg,y,s0,s01,s02,s1]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,A,J,M,ut,uv,av,I,D,B,high.eq,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,A,J,M,ut,uv,av,I,B,high.eq,lm,la,g,cg,y,s02,s1,s12]
    ·linarith only[lev,A,K,ut,I,D,B,ie,high.eq,high.w2,lm,g,cg,y,s0,s01,s02,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,A,J,F,M,um,ut,uv,I,D,B,high.eq,lm,la,g,cg,y,s0]
   ·rcases W high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,A,J,F,uv,av,I,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s1,s2]
     ·rcases y1 with s3|⟨s30,s31,s32,s33,s34⟩
      ·linarith only[lev,A,J,F,av,I,high.eq,high.w5,lm,la,g,cg,y,s02,s03,s1,s21,s3]
      ·linarith only[lev,A,J,F,M,uv,I,high.w5,lm,la,g,cg,y,s02,s03,s1,s21,s32]
    ·linarith only[lev,A,J,ut,av,I,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03,s1,s12]
    ·rcases V with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,A,J,F,ut,av,I,high.eq,lm,la,g,cg,y,s0,s02,s03,s1,s2]
     ·have s26:1≤e:=by have:=A;omega
      linarith only[lev,A,J,F,ut,av,I,high.eq,high.w2,lm,la,cg,y,s0,s02,s03,s23,s25]
    ·linarith only[lev,A,J,M,ut,av,I,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s11,s12]
    ·linarith only[lev,A,J,M,ut,av,I,high.w2,high.w5,lm,la,g,cg,y,s02,s03,s11,s12]
   ·linarith only[lev,A,J,F,ut,uv,av,cm,I,D,B,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,A,J,R,F,S,uv,ue,I,D,B,high.w2,high.w5,lm,la,g,cg,y]
theorem rG128y60p2:Rules53 .g 128 ⟨11330132400,7226699137,-23114238005,4720146739,6836977623,-10560988862,-2934514811,160831897,185315252,6096469778,47919821,960,-3640871207,2120,333102028,34905702,244860902⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.pay.pos
  have K:=h.q.hr
  have M:=h.bi
  have N:=h.cz
  have Q:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,M,re,h.so,J,A,un,yn,D,N,ezr,erz,kz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,M,B,K,re,J,ay,D,h.pay.floor,N,F,I,ezr,erz,az,ar,t,y,s01]
   ·linarith only[lev,M,B,K,re,J,A,ay,D,rb,N,F,I,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,M,B,K,Q,J,ut,ay,D,N,F,I,ezr,erz,az,ar,t,y,s03]
   ·linarith only[lev,M,B,K,A,un,yn,D,rb,N,F,I,ezr,erz,ar,t,y,h.oddLimit,s03]
   ·linarith only[lev,M,B,K,h.q.ha,Q,J,A,yn,D,N,F,I,ezr,erz,t,y,s02,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[lev,M,B,K,re,A,ay,D,rb,N,F,I,ezr,erz,ar,t,y,s03,s1]
    ·linarith only[lev,M,B,K,Q,J,yn,ay,D,N,F,I,ezr,erz,t,y,s0,s03,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,M,B,re,A,ay,D,N,F,I,ez,ezr,erz,ar,t,y,s03,s1,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[lev,h.q.hi,M,B,A,un,ay,D,N,F,I,ezr,erz,t,y,s03,s1,s21,s27]
   ·linarith only[lev,M,B,Q,A,un,ay,D,rb,N,F,I,ezr,erz,ar,t,y,h.oddLimit,s03]
  ·linarith only[lev,M,B,K,J,A,yn,D,rb,N,F,I,ez,ezr,erz,kwz,t,y]
  ·linarith only[lev,M,B,K,J,A,yn,D,rb,N,F,I,ez,ezr,erz,kwz,t,y]
  ·linarith only[lev,M,h.q.ha,h.q.he.2,h.so,A,uv,yn,D,h.pay.floor,N,F,I,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.floor
  have B:=h.pay.pole.1
  have D:=h.q.hv.2
  have F:=h.q.he.2
  have I:=h.q.hi
  have J:=h.q.ha
  have K:=h.q.hL
  have M:=h.q.hX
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
   ·linarith only[lev,I,N,D,h.q.hK,J,F,R,B,uv,yn,h.q.hc,A,Q,K,M,hg,her,y,s0]
   ·linarith only[lev,I,N,D,h.q.hK,J,F,R,B,uv,yn,h.q.hc,A,Q,K,M,hg,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,I,N,D,J,R,uv,ue,yn,cm,A,Q,K,ef,her,lf,t,y,x,s0]
    ·linarith only[lev,I,N,D,J,F,R,h.pay.pos,B,uv,av,yn,h.q.hc,Q,K,hg,t,y,x,s0]
   ·linarith only[lev,I,N,D,J,F,R,B,uv,yn,cm,A,Q,K,M,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,I,N,D,J,F,R,B,uv,yn,cm,A,Q,M,ef,gr,her,lf,y2,l]
   ·linarith only[lev,I,N,D,J,F,R,B,uv,yn,cm,A,Q,K,M,gr,her,lf,z3,y]
  ·linarith only[lev,I,N,D,J,F,R,uv,ue,yn,cm,A,Q,K,M,ef,gr,her,lf,y]
  ·linarith only[lev,I,N,D,J,F,B,uv,yn,cm,A,Q,K,M,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.pay.floor
  have J:=h.bi
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=S;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,J,F,Q,D,K,B,A,uv,yn,R,I,N,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,J,F,Q,D,K,B,A,uv,yn,R,I,N,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,Q,D,re,K,B,A,uv,ue,yn,R,N,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,J,F,Q,D,K,B,A,uv,yn,R,I,N,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,yn,cm,rb,N,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,J,F,D,K,B,A,uv,ue,yn,cm,N,hs,rv,lmu,xmu,t,y,g,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,J,F,re,K,B,ut,ue,yn,cm,N,ie,hk,rv,l,x,y,g,s1]
     ·have s16:1≤e:=by have:=S;omega
      have s17:=hv s1
      rcases splitGap53 h.q.hp (by decide) (0) with s2|s2
      ·linarith only[lev,S,J,D,K,B,A,uv,yn,cm,N,hs,rv,l,x,y,g,s17,s2]
      ·linarith only[lev,S,J,F,D,K,B,A,uv,yn,cm,N,hs,rv,l,x,y,g,s2]
    ·linarith only[lev,J,F,re,K,B,av,ue,ay,cm,N,ie,hk,rv,l,x,y,g,s0,s01]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,J,F,h.q.hK,Q,D,K,uv,yn,R,I,rb,N,h.q.hL,h.q.hX,hg,hs,y,h.limit,s0]
   ·linarith only[lev,J,F,D,K,B,A,uv,ue,yn,R,N,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.hX
  have D:=h.q.hv.2
  have F:=h.q.he.2
  have I:=h.q.hL
  have J:=h.pay.pole.1
  have K:=h.cz
  have M:=h.bi
  have N:=h.pay.floor
  have Q:=h.q.hc
  have R:=h.so
  have S:=h.b0
  have U:=h.q.ha
  have V:=h.q.hp
  have W:=h.q.hi
  have y0:=h.mains60
  have y1:=h.vCases
  have y2:=h.modT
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
   ·linarith only[lev,S,D,F,R,A,J,uv,yn,Q,K,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,S,D,F,A,J,ut,uv,av,yn,Q,K,I,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,S,D,U,F,A,J,uv,yn,Q,K,B,hg,high.eq,high.w2,lm,la,y,t,l]
   ·rcases splitGap53 V (by decide) (56) with s0|s0
    ·linarith only[lev,S,D,U,F,R,A,ut,av,yn,Q,K,I,B,hg,high.eq,la,y,t,s0]
    ·rcases y1 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases y0 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·linarith only[lev,S,R,A,av,yn,Q,K,I,B,hg,ie,high.eq,la,y,t,s0,s1,s2,s4]
        ·rcases step53 i 0 with s5|s5
         ·linarith only[lev,S,F,R,A,yn,Q,K,I,B,hg,high.eq,la,y,t,s0,s1,s2,s3,s5]
         ·rcases splitGap53 y2 (by decide) (0) with s6|s6
          ·linarith only[lev,R,A,av,yn,Q,cm,K,I,B,high.eq,la,y,t,s0,s1,s2,s3,s5,s6]
          ·rcases step53 a (0) with s7|s7
           ·linarith only[lev,R,A,av,yn,cm,K,I,B,high.eq,la,g,y,t,s0,s1,s4,s5,s6,s7]
           ·linarith only[lev,F,R,A,yn,Q,K,I,B,hg,high.eq,la,y,t,s0,s1,s3,s5,s6,s7]
       ·linarith only[lev,F,R,A,uv,ay,Q,K,I,B,hg,high.eq,la,y,t,s0,s1,s2,s21,s32]
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,U,R,A,J,av,yn,Q,K,I,B,hg,ie,high.eq,la,y,t,s0,s1,s3]
       ·rcases step53 i 0 with s4|s4
        ·linarith only[lev,S,F,R,A,ut,yn,Q,K,I,B,hg,high.eq,la,y,t,s0,s1,s2,s4]
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,R,A,ut,av,yn,cm,K,I,B,high.eq,la,g,y,t,s0,s1,s3,s4,s5]
         ·linarith only[lev,D,F,R,A,ut,yn,Q,K,I,B,hg,high.eq,la,y,t,s0,s1,s2,s5]
      ·linarith only[lev,S,U,R,A,J,uv,yn,Q,K,I,B,high.eq,la,y,t,s0,s1,s22,s23]
      ·linarith only[lev,U,R,A,J,uv,yn,Q,N,K,I,B,ie,high.eq,la,y,t,s0,s1,s21]
      ·linarith only[lev,S,U,R,A,J,uv,yn,Q,K,I,B,high.eq,la,y,t,s0,s1,s21,s24]
     ·have s16:1≤e:=by have:=W;omega
      rcases splitGap53 V (by decide) (57) with s2|s2
      ·linarith only[lev,S,D,F,A,J,uv,yn,Q,K,I,B,hg,high.eq,la,y,t,s11,s13,s2]
      ·linarith only[lev,W,M,D,R,A,J,uv,ay,cm,K,I,B,ie,high.eq,g,y,t,s11,s2]
   ·linarith only[lev,S,D,F,R,A,J,uv,yn,Q,K,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,S,D,F,A,J,ut,uv,av,yn,Q,K,I,hg,high.eq,high.w2,la,y,t,x]
   ·rcases y0 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,M,D,F,A,uv,av,yn,cm,K,B,high.w2,high.w5,lm,g,y,t,l,s01,s1]
     ·rcases splitGap53 V (by decide) (42) with s2|s2
      ·rcases splitGap53 y2 (by decide) (0) with s3|s3
       ·linarith only[lev,M,D,F,A,uv,av,yn,cm,K,B,high.w2,high.w5,lm,g,y,t,l,s01,s3]
       ·rcases splitGap53 y2 (by decide) (10) with s4|s4
        ·linarith only[lev,M,D,F,av,yn,cm,N,K,B,high.eq,high.w2,lm,g,y,t,l,s01,s2,s4]
        ·linarith only[lev,M,D,F,av,yn,cm,N,K,B,high.eq,high.w2,high.w5,lm,g,y,t,l,s2,s4]
      ·linarith only[lev,M,D,uv,av,ay,cm,N,K,B,ie,high.w2,high.w5,g,y,t,l,s01,s11,s2]
    ·linarith only[lev,M,D,ut,av,yn,ay,cm,K,B,ie,high.eq,high.w2,g,y,t,l,s0,s02,s03]
    ·rcases y1 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,M,F,ut,yn,cm,K,B,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s01,s03,s1]
     ·have s16:1≤e:=by have:=W;omega
      linarith only[lev,M,D,F,ut,ay,cm,K,B,high.eq,high.w2,high.w5,g,y,t,l,s03,s1,s11,s15]
    ·linarith only[lev,M,D,F,A,ut,uv,av,yn,cm,K,B,high.w2,high.w5,lm,g,y,t,l,s03]
    ·linarith only[lev,M,D,F,A,ut,uv,av,yn,cm,K,B,high.w2,high.w5,lm,g,y,t,l,s03]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases y0 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,M,D,F,A,uv,av,yn,cm,N,K,I,B,high.w2,high.w5,lm,g,y7,eq7,s01]
     ·linarith only[lev,M,D,U,J,uv,yn,cm,K,I,B,high.eq,high.w2,high.w5,la,g,y7,eq7,s02,s03]
     ·linarith only[lev,M,D,F,A,J,uv,ay,cm,N,K,I,B,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,M,D,F,A,ut,uv,av,yn,cm,K,I,B,high.w2,high.w5,la,g,y7,eq7,s03]
     ·linarith only[lev,M,D,F,A,ut,uv,av,yn,cm,K,I,B,high.w2,high.w5,la,g,y7,eq7,s03]
    ·linarith only[lev,M,D,F,A,J,ut,uv,av,yn,cm,N,K,I,B,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases y0 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,S,D,F,R,A,uv,yn,K,I,B,high.eq,high.w2,lm,la,g,cg,y,s0,s1]
    ·linarith only[lev,S,D,F,R,A,uv,yn,K,B,high.eq,high.w2,lm,la,g,cg,y,s0,s1,s12]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,M,D,F,A,uv,av,yn,ay,K,I,B,high.w2,high.w5,g,cg,y,s01,s1,s2]
     ·rcases splitGap53 V (by decide) (84) with s3|s3
      ·linarith only[lev,M,D,U,F,A,av,yn,K,I,B,high.w2,high.w5,lm,g,cg,y,s01,s1,s3]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,M,av,yn,ay,N,K,I,B,ie,high.eq,high.w2,lm,g,cg,y,s01,s1,s21,s4]
       ·rcases h.uCases with s5|⟨s50,s51,s52,s53,s54⟩
        ·rcases splitGap53 y2 (by decide) (0) with s6|s6
         ·linarith only[lev,M,D,F,A,uv,av,ay,K,I,B,high.w2,high.w5,g,cg,y,s01,s1,s5,s6]
         ·rcases step53 a (0) with s7|s7
          ·linarith only[lev,M,av,yn,N,K,I,B,high.eq,high.w2,lm,g,cg,y,s01,s1,s21,s3,s4,s7]
          ·rcases splitGap53 V (by decide) (85) with s8|s8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s9|s9
            ·rcases step53 i 0 with s10|s10
             ·linarith only[lev,M,F,yn,N,K,I,B,high.w5,lm,g,cg,y,s01,s1,s21,s5,s7,s8,s10]
             ·linarith only[lev,M,ay,N,K,I,B,high.eq,lm,g,cg,y,s01,s1,s21,s3,s4,s5,s9,s10]
            ·linarith only[lev,M,D,F,ya,N,K,I,B,high.w5,lm,g,cg,y,s01,s1,s21,s5,s8,s9]
           ·linarith only[lev,M,A,ay,K,I,B,ie,high.eq,high.w2,high.w5,g,cg,y,s01,s1,s21,s4,s5,s8]
        ·rcases splitGap53 V (by decide) (85) with s6|s6
         ·linarith only[lev,M,D,F,A,uv,ay,K,I,B,high.w5,lm,g,cg,y,s01,s1,s21,s52,s6]
         ·linarith only[lev,M,A,uv,ay,K,I,B,ie,high.w5,lm,g,cg,y,s01,s1,s21,s4,s52,s6]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,S,D,U,F,A,J,uv,yn,K,I,B,high.eq,high.w2,la,g,cg,y,s02,s1]
    ·linarith only[lev,S,D,F,A,J,uv,av,yn,K,B,high.eq,high.w2,la,g,cg,y,s02,s1,s12]
    ·rcases y1 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·rcases splitGap53 V (by decide) (85) with s4|s4
       ·linarith only[lev,M,ut,av,yn,K,I,B,ie,high.eq,high.w2,g,cg,y,s01,s02,s03,s1,s3,s4]
       ·linarith only[lev,M,ut,yn,K,I,B,high.eq,high.w2,g,cg,y,s0,s01,s02,s03,s1,s2,s3,s4]
      ·rcases splitGap53 V (by decide) (84) with s4|s4
       ·linarith only[lev,M,D,U,ut,av,yn,K,I,B,high.w2,high.w5,g,cg,y,s01,s02,s03,s1,s4]
       ·linarith only[lev,M,ut,av,yn,K,I,B,ie,high.eq,g,cg,y,s0,s02,s03,s1,s2,s3,s4]
     ·have s26:1≤e:=by have:=W;omega
      rcases splitGap53 V (by decide) (85) with s3|s3
      ·linarith only[lev,M,D,ut,av,yn,K,I,B,high.eq,high.w2,g,cg,y,s02,s03,s1,s2,s21,s3]
      ·linarith only[lev,W,M,ut,uv,ay,K,I,B,high.eq,high.w2,g,cg,y,s02,s03,s1,s21,s25,s3]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,S,D,F,R,A,J,uv,yn,K,I,B,high.eq,high.w2,lm,la,g,cg,y,s1]
    ·linarith only[lev,S,D,F,R,A,J,ut,uv,yn,K,B,high.eq,high.w2,la,g,cg,y,s1,s12]
    ·rcases y1 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 V (by decide) (84) with s3|s3
      ·linarith only[lev,M,D,U,F,ut,av,yn,K,I,B,high.w2,high.w5,lm,g,cg,y,s03,s1,s3]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,M,ut,ay,K,I,B,ie,high.w2,high.w5,lm,g,cg,y,s0,s01,s03,s1,s2,s4]
       ·rcases step53 a (0) with s5|s5
        ·linarith only[lev,W,M,ut,av,yn,K,I,B,high.eq,lm,g,cg,y,s03,s1,s2,s3,s4,s5]
        ·rcases splitGap53 V (by decide) (85) with s6|s6
         ·linarith only[lev,M,F,ut,yn,K,I,B,high.eq,lm,g,cg,y,s0,s01,s03,s1,s2,s5,s6]
         ·linarith only[lev,M,D,ut,ay,K,I,B,ie,high.w2,high.w5,lm,g,cg,y,s0,s03,s1,s2,s6]
     ·have s26:1≤e:=by have:=W;omega
      linarith only[lev,W,M,F,ut,ay,K,I,B,high.eq,high.w2,g,cg,y,s02,s03,s1,s2,s21,s25]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,S,D,U,A,J,uv,yn,K,I,B,high.eq,high.w2,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,S,D,R,A,ut,uv,yn,K,B,high.eq,high.w2,lm,la,g,cg,y,s02,s1,s12]
    ·linarith only[lev,M,D,F,A,ut,uv,av,ay,K,I,B,high.w2,high.w5,lm,g,cg,y,s03,s1]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[lev,S,D,U,A,J,uv,yn,K,I,B,high.eq,high.w2,lm,la,g,cg,y,s02,s1]
    ·linarith only[lev,S,D,R,A,ut,uv,yn,K,B,high.eq,high.w2,lm,la,g,cg,y,s02,s1,s12]
    ·linarith only[lev,M,D,F,A,ut,uv,av,ay,K,I,B,high.w2,high.w5,lm,g,cg,y,s03,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,S,D,F,R,A,J,uv,yn,K,I,B,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,S,D,F,R,A,J,uv,ue,yn,K,high.eq,high.w2,lm,la,cg,y,s0,s02,s03]
   ·linarith only[lev,M,D,F,R,A,J,uv,ay,cm,K,I,B,high.eq,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,S,D,F,R,A,J,uv,ue,yn,K,I,B,high.eq,high.w2,lm,la,g,cg,y]
theorem rG128a62p0:Rules53 .g 128 ⟨583451,536198,-597316,150000,343485,-35677,-101071,0,16162,3126,9013,62088,-188624,0,18737,12488,8468⟩:=by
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
  have N:=h.q.hr
  have Q:=h.bi
  have R:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,J,K,h.q.hi,h.so,ur,yn,ezr,kz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[D,F,I,J,N,Q,R,h.q.hv.1,h.limit,h.pay.floor,lev,ezr,erz,az,t,y,s01]
   ·linarith only[A,B,D,F,I,J,N,R,h.so,h.limit,rb,lev,ezr,erz,t,y,s01]
   ·linarith only[D,F,I,J,Q,R,h.q.hv.1,h.limit,ut,lev,erz,az,t,y,s0,s02,s03]
   ·linarith only[A,D,F,I,J,K,N,Q,h.limit,av,yn,rb,lev,ezr,erz,t,y,s03]
   ·linarith only[B,D,F,I,J,Q,R,h.limit,ut,lev,ezr,erz,az,t,y,s02,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[A,D,F,I,J,N,Q,R,h.limit,rb,lev,ezr,erz,t,y,s03,s1]
    ·linarith only[D,F,I,J,N,Q,R,h.so,h.limit,lev,ezr,erz,t,y,s03,s1,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[A,D,F,I,J,N,Q,R,h.limit,rb,lev,ezr,t,y,s03,s1,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[A,D,F,I,J,Q,h.q.hi,h.limit,rb,lev,ezr,erz,t,y,s03,s21,s27]
   ·linarith only[A,D,F,I,J,Q,R,h.q.hi,h.limit,un,rb,lev,ezr,erz,t,y,s03]
  ·linarith only[B,D,F,I,J,Q,R,h.limit,h.pay.floor,ut,av,rb,lev,ezr,az,t,y]
  ·linarith only[B,D,F,I,J,N,Q,R,h.limit,ut,av,rb,lev,erz,az,t,y]
  ·linarith only[B,D,F,I,J,h.so,h.pay.floor,ut,uv,av,rb,lev,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.pay.pos
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[hg,A,B,J,K,h.q.hc,h.q.hv.2,h.q.hK,h.bi,h.so,uv,av,uk,lev,her,lf,y,s0]
   ·linarith only[hg,ie,A,B,F,I,J,K,M,h.q.hc,h.q.hs,h.so,av,lev,her,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only[hg,ie,B,J,M,h.q.hc,h.q.hs,h.so,ut,uv,av,ur,lev,gr,her,t,y,x]
   ·linarith only[B,F,J,K,M,h.q.hc,h.so,h.limit,ut,uv,av,lev,ef,gr,her,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[hg,ie,B,K,M,h.q.hc,h.q.hs,h.so,ut,uv,av,ur,lev,gr,her,y,l,y2]
   ·linarith only[hg,ie,B,J,K,M,h.q.hc,ut,uv,av,ur,lev,ef,gr,her,lf,y,z3]
  ·linarith only[ie,B,F,J,K,M,h.q.hc,h.limit,ut,uv,av,lev,ef,gr,her,lf,t,y]
  ·linarith only[ie,hw,B,F,J,K,M,h.q.hc,ut,uv,av,lev,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.hi
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[hg,hs,A,B,I,J,K,R,h.q.hs,re,av,rb,lev,rv,lmu,xmu,t,y,s0]
    ·linarith only[hg,hs,B,F,I,J,K,ut,uv,av,ur,ue,lev,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,I,J,K,R,h.q.hs,re,av,rb,lev,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[hg,hs,B,F,I,J,K,ut,av,ur,ue,rb,lev,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,J,K,R,h.q.hL,h.q.hs,re,av,cm,rb,lev,rv,lmu,xmu,t,y,s0]
    ·linarith only[hg,hs,B,F,I,J,K,ut,av,ur,ue,rb,lev,rv,lmu,xmu,t,y,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hs,A,B,J,K,Q,h.oddLimit,ur,ue,yn,cm,rv,g,l,x,y]
     ·have s16:1≤e:=by have:=Q;omega
      have s17:=hv s1
      linarith only[hs,B,F,J,K,ut,av,ur,ue,cm,rb,rv,g,l,x,y,s17]
    ·linarith only[hs,B,J,K,h.q.hs,h.oddLimit,av,ur,ue,yn,cm,rv,g,l,x,y,s02]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hs,hL,hX,A,B,I,J,K,R,h.q.hs,re,av,rb,lev,rv,xmu,g,y,s0]
   ·linarith only[hs,hL,B,F,I,J,K,ut,av,ur,ue,rb,lev,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.hX
  have D:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.cz
  have K:=h.pay.floor
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.bi
  have U:=h.q.hp
  have V:=h.so
  have W:=h.q.hv.1
  have y0:=h.vCases
  have y1:=h.q.hv.2
  have y2:=h.mains60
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
   ·linarith only[A,D,N,Q,R,V,h.q.hs,av,lev,hg,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,D,F,N,Q,R,V,h.q.hs,av,lev,hg,la,lb,t,x,y,high.eq,high.w2]
   ·linarith only[A,B,D,K,N,Q,R,V,h.q.hs,av,lev,hg,lm,la,t,l,y,high.eq]
   ·rcases splitGap53 U (by decide) (56) with s0|s0
    ·linarith only[A,B,F,I,N,Q,R,V,W,ut,av,lev,hg,la,t,y,s0,high.eq]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases y2 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[A,B,F,N,Q,R,V,W,av,lev,hg,la,t,y,s2,s4,s5,high.eq]
         ·linarith only[A,B,F,M,N,V,h.q.he.1,av,cm,lev,ie,g,t,y,s2,s3,s5,high.eq]
        ·rcases step53 i 0 with s5|s5
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[A,B,F,I,N,Q,R,W,av,lev,hg,la,t,y,s2,s5,s6,high.eq]
          ·linarith only[A,B,F,K,M,N,R,V,av,lev,la,t,y,s2,s21,s4,s6,high.eq]
         ·rcases splitGap53 h.modT (by decide) (0) with s6|s6
          ·linarith only[A,B,F,N,R,V,av,lev,hg,la,t,y,s0,s2,s4,s5,s6,high.eq]
          ·linarith only[A,B,F,K,N,R,V,av,lev,hg,la,t,y,s0,s4,s5,s6,high.eq]
       ·linarith only[A,B,F,K,M,N,R,V,W,ut,av,lev,hg,t,y,s0,s32,high.eq]
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 U (by decide) (57) with s4|s4
        ·linarith only[A,B,F,N,Q,R,V,W,ut,av,lev,hg,ie,t,y,s3,s4,high.eq]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·linarith only[A,B,F,M,S,V,h.q.he.1,ut,ay,cm,lev,ie,g,t,y,s2,s4,s5,high.eq]
         ·linarith only[A,B,F,M,N,R,V,ut,av,ya,lev,hg,t,y,s1,s2,s4,s5,high.eq]
       ·rcases step53 i 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[A,B,F,I,N,Q,R,W,ut,av,lev,hg,la,t,y,s4,s5,high.eq]
         ·linarith only[A,B,F,M,N,V,ut,av,cm,lev,la,g,t,y,s1,s3,s5,high.eq]
        ·rcases step53 a (0) with s5|s5
         ·linarith only[A,B,F,V,ut,av,cm,lev,ie,la,g,t,y,s0,s3,s4,s5,high.eq]
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[A,B,F,I,N,R,V,W,ut,lev,hg,t,y,s2,s4,s5,s6,high.eq]
          ·linarith only[A,B,F,K,N,R,V,ut,av,lev,hg,t,y,s3,s4,s5,s6,high.eq]
      ·linarith only[A,B,D,F,K,N,R,V,ut,av,lev,lm,t,y,s0,s22,s23,high.eq]
      ·linarith only[A,B,F,K,N,Q,R,V,h.q.hs,ut,av,lev,hg,t,y,s0,s21,high.eq]
      ·linarith only[A,B,F,N,R,V,h.q.he.1,h.q.hs,ut,av,lev,hg,t,y,s0,s21,s24,high.eq]
     ·have s16:1≤e:=by have:=M;omega
      rcases splitGap53 U (by decide) (57) with s2|s2
      ·linarith only[A,B,F,I,M,N,R,ut,av,lev,hg,la,t,y,s11,s13,s2,high.eq]
      ·linarith only[A,B,D,F,M,N,V,uv,cm,lev,ie,g,t,y,s11,s16,s2,high.eq]
   ·linarith only[A,D,K,N,Q,R,V,ut,av,lev,hg,lm,la,t,l,x,y,high.eq]
   ·rcases y0 with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 h.modT (by decide) (12) with s1|s1
     ·rcases splitGap53 h.modT (by decide) (2) with s2|s2
      ·rcases splitGap53 U (by decide) (44) with s3|s3
       ·linarith only[A,F,N,Q,R,V,W,ut,av,lev,hg,la,t,x,y,s3,high.eq]
       ·linarith only[A,D,F,M,N,V,h.q.he.1,ut,av,cm,lev,ie,g,t,x,y,s3,high.eq]
      ·linarith only[A,F,K,N,Q,R,V,av,lev,hg,lm,la,t,x,y,s2,high.eq,high.w2]
     ·linarith only[A,F,K,N,Q,V,h.q.hs,av,cm,lev,lm,g,t,x,y,s1,high.eq,high.w2]
    ·have s06:1≤e:=by have:=M;omega
     linarith only[A,F,K,M,N,R,V,ut,av,lev,hg,la,t,x,y,s01,s03,high.eq]
   ·rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[B,K,S,y1,uv,av,cm,lev,ie,lm,g,t,l,y,s01,high.eq,high.w2,high.w5]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[B,M,S,ut,av,cm,lev,lm,g,t,l,y,s0,s01,s03,high.eq,high.w2,high.w5]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[B,S,ut,av,cm,lev,g,t,l,y,s01,s02,s03,s1,s16,high.eq,high.w2,high.w5]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (42) with s2|s2
      ·linarith only[B,I,S,ut,cm,lev,lm,g,t,l,y,s0,s01,s03,s2,high.eq,high.w2,high.w5]
      ·linarith only[B,S,y1,ut,cm,lev,lm,g,t,l,y,s0,s01,s03,s1,s2,high.w2,high.w5]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[B,I,M,S,ut,av,cm,lev,lm,g,t,l,y,s03,s1,s11,high.w2,high.w5]
    ·linarith only[B,Q,S,h.q.he.1,ut,av,cm,lev,ie,lm,g,t,l,y,s03,s04,high.w2,high.w5]
    ·linarith only[A,B,S,ut,uv,av,cm,lev,ie,lm,g,t,l,y,s03,s04,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[A,B,F,K,S,V,h.q.he.1,av,cm,lev,lm,la,g,t,y7,s01,high.w2,high.w5]
     ·linarith only[A,B,F,Q,V,h.q.he.1,ut,av,cm,lev,la,g,t,y7,s01,s03,high.w2,high.w5]
     ·linarith only[A,B,F,K,S,V,ut,uv,av,cm,lev,lm,g,t,y7,s03,high.w2,high.w5]
     ·linarith only[A,B,F,Q,h.q.he.1,ut,av,cm,lev,ie,lm,la,g,t,y7,s04,high.w2,high.w5]
     ·linarith only[A,B,F,S,V,ut,uv,av,cm,lev,lm,g,t,y7,s03,s04,high.w2,high.w5]
    ·linarith only[A,B,F,K,Q,S,y1,ut,av,cm,lev,ie,lm,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,F,K,N,Q,V,h.q.he.1,av,lev,lm,g,cg,y,s0,s1,high.eq,high.w2]
    ·linarith only[A,B,K,N,Q,V,h.q.he.1,av,lev,lm,g,cg,y,s0,s1,s12,high.eq,high.w2]
    ·linarith only[B,F,K,S,y1,uv,av,lev,ie,lm,g,cg,y,s01,s1,high.eq,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,K,N,Q,V,h.q.he.1,av,lev,lm,g,cg,y,s1,high.eq,high.w2]
    ·linarith only[A,B,D,K,N,Q,V,h.q.he.1,av,lev,lm,g,cg,y,s1,s12,high.eq,high.w2]
    ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·rcases splitGap53 U (by decide) (85) with s4|s4
       ·linarith only[B,F,S,ut,av,lev,lm,g,cg,y,s01,s03,s1,s3,s4,high.eq,high.w2,high.w5]
       ·linarith only[B,F,M,S,ut,av,lev,g,cg,y,s0,s01,s03,s1,s4,high.eq,high.w2,high.w5]
      ·rcases splitGap53 U (by decide) (84) with s4|s4
       ·linarith only[B,F,Q,S,ut,av,lev,g,cg,y,s01,s02,s03,s1,s4,high.eq,high.w2,high.w5]
       ·linarith only[B,F,S,ut,av,lm,g,cg,y,s01,s02,s03,s1,s3,s4,high.eq,high.w2,high.w5]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[B,F,S,ut,av,lev,g,cg,y,s01,s02,s03,s1,s2,s26,high.eq,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,N,Q,V,av,lev,lm,la,g,cg,y,s02,s03,s1,high.eq]
    ·linarith only[A,B,D,N,V,av,lev,lm,la,g,cg,y,s02,s03,s1,s12,high.eq,high.w2]
    ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (84) with s3|s3
      ·linarith only[B,F,I,S,y1,ut,av,lev,lm,g,cg,y,s01,s03,s1,s3,high.w2,high.w5]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[B,F,M,S,ut,lev,lm,g,cg,y,s0,s01,s03,s1,s2,s4,high.w2,high.w5]
       ·rcases step53 a (0) with s5|s5
        ·linarith only[B,F,I,M,S,ut,av,lm,g,cg,y,s03,s1,s3,s5,high.eq,high.w2,high.w5]
        ·rcases splitGap53 U (by decide) (85) with s6|s6
         ·linarith only[B,F,I,S,ut,lm,g,cg,y,s0,s01,s03,s1,s2,s3,high.eq,high.w2,high.w5]
         ·linarith only[B,F,S,y1,ut,lev,lm,g,cg,y,s0,s01,s03,s1,s2,s6,high.w2,high.w5]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[B,F,I,M,S,ut,lev,lm,g,cg,y,s03,s1,s2,s21,s25,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,K,N,Q,V,h.q.he.1,av,lev,lm,g,cg,y,s1,high.eq,high.w2]
    ·linarith only[A,B,D,K,N,Q,V,h.q.he.1,av,lev,lm,g,cg,y,s1,s12,high.eq,high.w2]
    ·linarith only[B,F,Q,S,h.q.he.1,ut,av,lev,ie,lm,g,cg,y,s03,s04,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,K,N,Q,V,av,lev,lm,g,cg,y,s01,s04,s1,high.eq]
    ·linarith only[A,B,D,N,Q,V,av,lev,lm,g,cg,y,s01,s04,s1,s12,high.eq,high.w2]
    ·linarith only[A,B,F,S,V,ut,av,lev,ie,lm,g,cg,y,s03,s04,s1,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[A,B,D,F,K,N,Q,V,ut,av,lev,lm,la,g,cg,y,s0,high.eq]
   ·linarith only[A,D,K,N,Q,V,h.q.he.1,h.q.hs,av,lev,lm,cg,y,s0,s02,s03,high.eq,high.w2]
   ·linarith only[A,B,F,K,N,Q,V,h.q.he.1,ut,av,lev,lm,g,cg,y,s0,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,B,D,F,K,N,Q,V,h.q.he.1,h.q.hs,av,lev,lm,g,cg,y,high.eq,high.w2]
theorem rG128a62p1:Rules53 .g 128 ⟨648985,594842,-590699,150000,337961,-342731,-102154,1,32602,250366,8883,72632,-184107,66,17946,11862,8527⟩:=by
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
  have N:=h.q.hr
  have Q:=h.bi
  have R:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,M,Q,h.q.hi,h.so,ue,yn,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[B,D,F,I,M,N,Q,R,h.limit,re,ut,ay,lev,ezr,erz,az,t,y,s01]
   ·linarith only[B,D,F,I,M,Q,h.q.hs,h.so,h.limit,re,ut,yn,rb,lev,ezr,erz,t,y,s01]
   ·linarith only[B,D,F,I,M,Q,R,h.limit,ut,ay,lev,ezr,erz,az,t,y,s0,s02,s03]
   ·linarith only[A,D,F,I,M,N,Q,h.limit,ut,ur,ue,yn,rb,lev,ezr,erz,t,y,s03]
   ·linarith only[B,D,F,I,M,Q,h.q.hs,h.limit,re,ut,yn,lev,ezr,erz,az,t,y,s02,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[A,D,F,I,M,Q,R,h.limit,ut,ay,rb,lev,ez,ezr,erz,t,y,s03,s1]
    ·linarith only[D,F,I,M,Q,h.so,h.limit,re,ut,yn,rb,lev,ezr,erz,t,y,s03,s1,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[A,D,F,I,M,Q,h.q.he.2,h.q.hi,h.limit,re,ay,lev,ezr,erz,t,y,s03,s1,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[A,D,F,I,M,Q,h.q.hi,h.limit,ue,ay,rb,lev,ezr,erz,t,y,s03,s21,s27]
   ·linarith only[A,D,F,I,M,Q,R,h.q.hi,h.limit,un,ay,rb,lev,ez,ezr,erz,t,y,s03]
  ·linarith only[B,D,F,I,M,Q,R,h.limit,re,ut,ay,rb,lev,ez,ezr,erz,az,t,y]
  ·linarith only[B,D,F,I,M,N,Q,h.q.hs,h.limit,re,ut,yn,rb,lev,ezr,erz,az,t,y]
  ·linarith only[D,F,I,M,h.q.he.2,h.q.hs,h.so,h.pay.floor,ut,av,uk,ay,lev,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.pay.pos
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[hg,A,B,D,J,K,N,h.q.hc,h.q.hv.2,h.q.hK,h.bi,h.so,uv,av,yn,lev,her,lf,y,s0]
   ·linarith only[hg,A,B,F,I,J,K,M,N,h.q.hc,h.q.hK,h.q.hs,h.so,av,yn,lev,her,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only[hg,ie,B,J,M,N,h.q.hc,h.q.hi,h.so,ut,uv,av,ay,lev,gr,her,lf,t,y,x]
   ·linarith only[B,F,J,K,M,N,h.so,ut,uv,av,ay,cm,lev,ef,gr,her,lf,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[hg,ie,B,K,M,N,h.q.hc,h.so,ut,uv,av,ur,ay,lev,gr,her,lf,y,l,y2]
   ·linarith only[ie,B,F,J,K,M,N,h.q.hc,h.limit,ut,uv,av,ay,lev,ef,gr,her,lf,y,z3]
  ·linarith only[ie,B,F,J,K,M,N,h.q.hc,h.limit,ut,uv,av,ay,lev,ef,gr,her,lf,t,y]
  ·linarith only[ie,hw,B,J,K,M,N,h.q.hc,ut,uv,av,ay,cm,lev,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.hi
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[hg,hs,A,B,D,I,J,K,N,R,h.q.hs,re,av,yn,rb,lev,lmu,xmu,t,y,s0]
    ·linarith only[hg,hs,B,D,F,I,J,K,N,ut,uv,av,ue,ay,lev,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,I,J,K,N,R,h.q.hs,re,av,yn,rb,lev,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[hg,hs,B,F,I,J,K,N,ut,av,ur,ue,ay,rb,lev,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,J,K,N,h.q.hL,h.q.hs,re,ut,av,yn,cm,rb,lev,rv,lmu,xmu,t,y,s0]
    ·linarith only[hg,hs,B,F,I,J,K,N,ut,av,ur,ue,ay,rb,lev,rv,lmu,xmu,t,y,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hs,A,B,J,K,N,Q,h.oddLimit,ur,ue,yn,cm,rb,lev,rv,g,l,x,y]
     ·have s16:1≤e:=by have:=Q;omega
      have s17:=hv s1
      linarith only[hs,B,F,J,K,N,ut,av,ur,ue,yn,cm,rb,lev,rv,g,l,x,y,s17]
    ·linarith only[hs,B,F,J,K,N,h.q.hs,h.oddLimit,av,ur,ue,yn,cm,lev,rv,g,l,x,y,s02]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hg,hs,hL,hX,A,B,D,I,J,K,N,R,h.q.hs,re,av,yn,rb,lev,g,y,s0]
   ·linarith only[hs,hL,B,F,I,J,K,N,ut,av,ur,ue,ay,rb,lev,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.hX
  have D:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.cz
  have K:=h.pay.floor
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.bi
  have U:=h.q.hp
  have V:=h.so
  have W:=h.q.hv.1
  have y0:=h.vCases
  have y1:=h.q.hv.2
  have y2:=h.mains60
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
   ·linarith only[A,D,J,N,R,V,h.q.hs,av,yn,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,D,F,J,K,N,R,V,h.q.hs,av,yn,lev,hg,lm,la,lb,t,x,y,high.eq]
   ·linarith only[A,B,D,J,K,N,Q,R,V,h.q.hs,av,yn,lev,hg,lm,la,t,l,y,high.eq]
   ·rcases splitGap53 U (by decide) (56) with s0|s0
    ·linarith only[A,B,F,I,J,N,Q,R,V,W,ut,av,yn,lev,hg,la,t,y,s0,high.eq]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases y2 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[A,B,F,J,N,Q,R,V,W,av,yn,lev,hg,la,t,y,s2,s4,s5,high.eq]
         ·linarith only[A,B,F,J,M,N,V,h.q.he.1,av,yn,cm,lev,ie,g,t,y,s2,s3,s5,high.eq]
        ·rcases step53 i 0 with s5|s5
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[A,B,F,I,J,N,Q,R,W,av,yn,lev,hg,la,t,y,s2,s5,s6,high.eq]
          ·linarith only[A,B,F,J,K,M,N,R,V,av,yn,lev,la,t,y,s2,s21,s4,s6,high.eq]
         ·rcases splitGap53 h.modT (by decide) (0) with s6|s6
          ·linarith only[A,B,F,J,N,R,V,av,yn,lev,hg,la,t,y,s0,s2,s4,s5,s6,high.eq]
          ·linarith only[A,B,F,J,K,N,R,V,av,yn,lev,hg,la,t,y,s0,s4,s5,s6,high.eq]
       ·linarith only[A,B,F,I,J,M,N,R,V,W,ut,av,ay,lev,hg,t,y,s0,s32,high.eq]
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 U (by decide) (57) with s4|s4
        ·linarith only[A,B,F,J,N,Q,R,V,W,ut,av,yn,lev,hg,la,t,y,s3,s4,high.eq]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·linarith only[A,B,F,J,M,S,V,h.q.he.1,ut,ay,cm,lev,ie,g,t,y,s2,s4,s5,high.eq]
         ·linarith only[A,B,F,J,M,N,R,V,ut,av,ya,lev,hg,t,y,s1,s2,s4,s5,high.eq]
       ·rcases step53 i 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[A,B,F,I,J,N,Q,R,W,ut,av,yn,lev,hg,la,t,y,s4,s5,high.eq]
         ·linarith only[A,B,F,J,M,N,V,ut,av,yn,cm,lev,la,g,t,y,s1,s3,s5,high.eq]
        ·rcases step53 a (0) with s5|s5
         ·linarith only[A,B,F,J,V,ut,av,yn,cm,lev,ie,la,g,t,y,s0,s3,s4,s5,high.eq]
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[A,B,F,I,J,N,R,V,W,ut,yn,lev,hg,t,y,s2,s4,s5,s6,high.eq]
          ·linarith only[A,B,D,F,J,K,N,R,V,ut,av,yn,lev,hg,t,y,s4,s5,s6,high.eq]
      ·linarith only[A,B,D,F,J,K,N,R,V,ut,av,yn,lev,lm,la,t,y,s0,s22,high.eq]
      ·linarith only[A,B,F,J,K,N,Q,R,V,h.q.hs,ut,av,yn,lev,hg,t,y,s0,s21,high.eq]
      ·linarith only[A,B,F,J,K,N,R,V,h.q.hs,ut,av,yn,lev,hg,t,y,s0,s21,s24,high.eq]
     ·have s16:1≤e:=by have:=M;omega
      rcases splitGap53 U (by decide) (57) with s2|s2
      ·linarith only[A,B,F,I,J,M,N,R,ut,av,yn,lev,hg,la,t,y,s11,s13,s2,high.eq]
      ·linarith only[A,B,D,F,J,M,S,V,uv,ay,cm,lev,ie,g,t,y,s11,s16,s2,high.eq]
   ·linarith only[A,D,J,K,N,Q,R,V,ut,av,yn,lev,hg,lm,la,t,l,x,y,high.eq]
   ·rcases y0 with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 h.modT (by decide) (12) with s1|s1
     ·rcases splitGap53 h.modT (by decide) (2) with s2|s2
      ·rcases splitGap53 U (by decide) (44) with s3|s3
       ·linarith only[A,F,J,M,N,Q,R,W,h.q.he.1,ut,av,yn,lev,hg,la,t,x,y,s3,high.eq]
       ·linarith only[A,D,F,J,M,N,V,h.q.he.1,ut,av,yn,cm,lev,ie,g,t,x,y,s3,high.eq]
      ·linarith only[A,F,J,K,N,Q,R,V,av,yn,lev,hg,lm,la,t,x,y,s2,high.eq,high.w2]
     ·linarith only[A,D,F,J,K,N,Q,h.q.hs,av,yn,cm,lev,lm,la,g,t,x,y,s1,high.w2]
    ·have s06:1≤e:=by have:=M;omega
     linarith only[A,F,J,K,M,N,R,V,ut,av,yn,lev,hg,la,t,x,y,s01,s03,high.eq]
   ·rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[A,B,J,K,Q,S,h.q.he.1,av,yn,cm,lev,ie,lm,g,t,l,y,s01,high.w2,high.w5]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[B,J,M,S,ut,av,yn,cm,lev,lm,g,t,l,y,s0,s02,s03,s1,high.eq,high.w2]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[B,J,S,ut,av,ay,cm,lev,g,t,l,y,s01,s02,s03,s1,s16,high.eq,high.w2,high.w5]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (42) with s2|s2
      ·linarith only[B,I,J,S,ut,av,yn,cm,lev,lm,g,t,l,y,s0,s03,s2,high.eq,high.w2,high.w5]
      ·linarith only[B,J,M,S,ut,ay,cm,lev,lm,g,t,l,y,s0,s03,s1,s2,high.eq,high.w2,high.w5]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[B,I,J,M,S,ut,av,ay,cm,lev,g,t,l,y,s03,s1,s11,high.eq,high.w2,high.w5]
    ·linarith only[B,J,Q,S,h.q.he.1,ut,av,yn,cm,lev,ie,g,t,l,y,s03,s04,high.eq,high.w2,high.w5]
    ·linarith only[A,B,J,S,ut,uv,av,ay,cm,lev,ie,lm,g,t,l,y,s03,s04,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[A,B,F,J,K,h.q.he.1,ut,av,yn,cm,lev,lm,la,g,t,y7,s0,s01,high.w2,high.w5]
     ·linarith only[B,F,J,V,h.q.he.1,h.q.hs,ut,av,yn,cm,lev,lm,la,g,t,y7,s01,s03,high.w2,high.w5]
     ·linarith only[A,B,F,I,J,K,S,ut,uv,av,ay,cm,lev,lm,g,t,y7,s03,high.w2,high.w5]
     ·linarith only[A,B,F,J,V,h.q.he.1,h.q.hs,ut,av,yn,cm,lev,lm,la,g,t,y7,s04,high.w2,high.w5]
     ·linarith only[A,B,F,J,S,V,ut,av,ay,cm,lev,lm,la,g,t,y7,s03,s04,high.w2,high.w5]
    ·linarith only[A,B,F,J,K,Q,S,y1,ut,av,yn,cm,lev,ie,lm,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,F,J,K,N,Q,V,h.q.hs,av,yn,lev,lm,la,g,cg,y,s0,high.eq,high.w2]
    ·linarith only[A,B,J,K,N,V,h.q.hs,av,yn,lev,lm,la,g,cg,y,s0,s01,s1,s12,high.w2]
    ·linarith only[A,B,F,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s0,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,av,yn,lev,lm,la,g,cg,y,high.eq,high.w2]
    ·linarith only[A,B,D,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,lb,cg,y,s1,s12,high.w2]
    ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·rcases splitGap53 U (by decide) (85) with s4|s4
       ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s1,high.w2]
       ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lm,la,cg,y,s1,s4,high.w2]
      ·rcases splitGap53 U (by decide) (84) with s4|s4
       ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s1,high.w2]
       ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lm,la,cg,y,s1,s4,high.w2]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[A,B,D,F,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s1,s23,high.w2]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,av,yn,lev,lm,la,g,cg,y,high.eq,high.w2]
    ·linarith only[A,B,D,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,lb,cg,y,s1,s12,high.w2]
    ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (84) with s3|s3
      ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s1,high.w2]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lm,la,cg,y,s1,s3,high.w2]
       ·rcases step53 a (0) with s5|s5
        ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lm,la,cg,y,s1,s3,high.w2]
        ·rcases splitGap53 U (by decide) (85) with s6|s6
         ·linarith only[A,B,D,F,J,K,N,V,h.q.hs,ut,av,yn,lm,la,cg,y,s1,s3,s5,high.w2]
         ·linarith only[A,B,D,F,J,K,N,V,h.q.hs,ut,av,yn,lm,la,cg,y,s1,s5,s6,high.w2]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[A,B,D,F,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s1,s23,high.w2]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,av,yn,lev,lm,la,g,cg,y,s01,high.w2]
    ·linarith only[A,B,D,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s01,s1,s12,high.w2]
    ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s1,high.w2]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,av,yn,lev,lm,la,g,cg,y,s01,high.w2]
    ·linarith only[A,B,D,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s01,s1,s12,high.w2]
    ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,ut,av,yn,lev,lm,la,cg,y,s1,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[A,B,D,F,J,K,N,Q,V,h.q.hs,av,yn,lev,lm,la,g,cg,y,high.eq,high.w2]
   ·linarith only[A,D,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,lb,cg,y,s0,s02,s03,high.w2]
   ·linarith only[A,B,D,F,J,K,N,V,h.q.hs,ut,av,yn,lev,lm,la,g,cg,y,s0,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,B,D,F,J,K,N,V,ut,av,yn,cm,lev,lm,la,lb,cg,y,high.eq,high.w2]
theorem rG128a62p2:Rules53 .g 128 ⟨634280,623101,-585272,150000,333603,-471823,-102074,0,14679,136363,8807,70150,-180039,5,17170,11595,8526⟩:=by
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
  have N:=h.q.hr
  have Q:=h.bi
  have R:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[A,B,D,M,Q,h.q.hi,un,ue,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[B,D,F,I,M,Q,h.limit,re,ut,ue,lev,ez,ezr,erz,az,t,y,s01]
   ·linarith only[B,D,F,I,M,Q,h.limit,h.pay.floor,re,ut,ue,rb,lev,ezr,erz,t,y,s01]
   ·linarith only[B,D,F,I,M,Q,h.q.he.2,h.limit,ut,ue,lev,ez,ezr,erz,az,t,y,s03]
   ·linarith only[A,D,F,I,M,Q,h.limit,re,ut,ue,rb,lev,ez,ezr,erz,t,y,s03]
   ·linarith only[B,D,F,I,M,Q,h.limit,re,ut,ue,lev,ez,ezr,erz,az,t,y,s03]
   ·rcases h.noGPay with s1|⟨s1,s11⟩|s1
    ·linarith only[D,F,I,M,Q,h.limit,h.pay.floor,re,ut,rb,lev,ez,ezr,erz,t,y,s03,s1]
    ·linarith only[B,D,F,I,M,Q,h.q.hs,h.limit,re,ut,ue,lev,ezr,erz,t,y,s03,s11]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[A,D,F,I,M,Q,h.q.he.2,h.q.hi,h.limit,re,lev,ezr,erz,t,y,s03,s1,s2]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only[A,D,F,I,M,Q,h.q.hi,ue,rb,lev,ezr,erz,t,y,s03,s21,s26,s27]
   ·linarith only[A,D,F,I,M,Q,h.q.he.2,h.q.hi,h.limit,ue,rb,lev,ez,ezr,erz,t,y,s03]
  ·linarith only[B,D,F,I,M,Q,h.limit,h.pay.floor,re,ut,rb,lev,ez,ezr,erz,az,t,y]
  ·linarith only[B,D,F,I,M,Q,h.limit,h.pay.floor,re,ut,ue,rb,lev,ezr,erz,az,t,y]
  ·linarith only[D,F,I,M,h.q.he.2,h.q.hs,h.so,h.pay.floor,ut,av,uk,lev,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.he.2
  have F:=h.pay.pos
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[hg,A,B,D,J,K,M,N,h.q.hc,h.q.hv.2,h.q.hK,h.so,uv,av,lev,her,lf,y,s0]
   ·linarith only[hg,A,B,D,F,I,J,K,M,N,h.q.hc,h.q.hK,h.so,av,lev,her,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only[A,B,D,J,M,N,h.q.hv.2,h.so,ut,uv,av,cm,lev,ef,gr,her,lf,y,x]
   ·linarith only[A,B,D,J,K,M,N,h.so,ut,uv,av,cm,lev,ef,gr,her,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[A,B,D,K,M,N,h.q.hv.2,ut,uv,av,cm,lev,ef,gr,her,lf,t,l,y2]
   ·linarith only[B,D,F,J,K,M,N,h.q.hv.2,ut,uv,av,cm,lev,ef,gr,her,lf,y,z3]
  ·linarith only[D,F,J,K,M,N,h.q.hv.2,re,ut,uv,cm,lev,ef,gr,her,lf,t,y]
  ·linarith only[A,B,D,J,K,M,N,h.q.hv.2,ut,uv,av,cm,lev,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.hi
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[hg,hs,A,B,D,I,J,K,N,R,h.q.hs,re,av,rb,lev,lmu,xmu,t,y,s0]
    ·linarith only[hg,hs,B,D,F,I,J,K,N,ut,uv,av,ue,lev,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,D,I,J,K,N,R,h.q.hs,re,av,rb,lev,lmu,xmu,t,l,y,s0]
    ·linarith only[hg,hs,B,D,F,I,J,K,N,ut,av,ue,rb,lev,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[hs,A,B,D,J,K,N,h.q.hL,h.q.hs,re,ut,av,cm,rb,lev,lmu,xmu,t,y,s0]
    ·linarith only[hg,hs,B,D,F,I,J,K,N,ut,av,ue,rb,lev,rv,lmu,xmu,t,y,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[hs,A,B,D,F,J,K,N,Q,R,un,ue,cm,lev,g,l,x,y,s1]
     ·have s16:1≤e:=by have:=Q;omega
      have s17:=hv s1
      linarith only[hs,B,D,J,K,N,Q,ut,av,ue,cm,lev,rv,g,l,x,y,s11,s17]
    ·linarith only[hs,B,D,J,K,N,R,h.q.hs,re,av,ue,cm,rb,lev,g,l,x,y,s02]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hg,hs,hL,hX,A,B,D,I,J,K,N,R,h.q.hs,re,av,rb,lev,g,y,s0]
   ·linarith only[hs,hL,B,D,F,I,J,K,N,ut,av,ue,rb,lev,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.hX
  have D:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.cz
  have K:=h.pay.floor
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.q.ha
  have R:=h.q.hc
  have S:=h.bi
  have U:=h.q.hp
  have V:=h.so
  have W:=h.q.hv.1
  have y0:=h.vCases
  have y1:=h.q.hv.2
  have y2:=h.mains60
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
   ·linarith only[A,I,J,K,N,R,ut,av,lev,hg,lm,la,lb,t,l,x,y,high.eq,high.w2]
   ·linarith only[A,D,F,I,J,K,N,R,ut,av,lev,hg,lm,la,t,x,y,high.eq,high.w2]
   ·linarith only[A,B,D,I,J,K,N,Q,R,ut,av,lev,hg,lm,la,t,l,y,high.eq]
   ·rcases splitGap53 U (by decide) (56) with s0|s0
    ·linarith only[A,B,F,I,J,N,Q,R,V,W,ut,av,lev,hg,la,t,y,s0,high.eq]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases y2 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[A,B,F,J,M,N,R,V,W,ut,av,lev,hg,la,t,y,s2,s4,high.eq]
         ·linarith only[A,B,F,J,K,M,N,V,ut,av,cm,lev,la,t,y,s2,s4,s5,high.eq]
        ·rcases step53 i 0 with s5|s5
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[A,B,F,I,J,N,Q,R,W,av,lev,hg,la,t,y,s2,s5,s6,high.eq]
          ·linarith only[A,B,F,I,J,M,N,V,ut,cm,lev,la,t,y,s2,s21,s3,s6,high.eq]
         ·rcases splitGap53 h.modT (by decide) (0) with s6|s6
          ·linarith only[A,B,F,I,J,N,R,V,av,lev,hg,t,y,s0,s2,s21,s5,s6,high.eq]
          ·linarith only[A,B,F,I,J,N,R,V,av,lev,hg,la,t,y,s0,s21,s5,s6,high.eq]
       ·linarith only[A,B,F,I,J,M,N,R,V,W,ut,av,lev,hg,t,y,s0,s32,high.eq]
      ·rcases step53 e 0 with s3|s3
       ·rcases splitGap53 U (by decide) (57) with s4|s4
        ·linarith only[A,B,F,J,N,Q,R,V,W,ut,av,lev,hg,la,t,y,s3,s4,high.eq]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·linarith only[A,B,F,J,M,N,R,V,ut,av,cm,lev,la,t,y,s1,s3,s4,high.eq]
         ·linarith only[A,B,F,J,K,M,N,R,V,ut,av,ya,lev,t,y,s1,s3,s4,s5,high.eq]
       ·rcases step53 i 0 with s4|s4
        ·rcases splitGap53 U (by decide) (57) with s5|s5
         ·linarith only[A,B,F,I,J,N,Q,R,W,ut,av,lev,hg,la,t,y,s4,s5,high.eq]
         ·linarith only[A,B,F,I,J,M,N,V,ut,cm,lev,la,g,t,y,s1,s2,s5,high.eq]
        ·rcases step53 a (0) with s5|s5
         ·linarith only[A,B,F,J,V,ut,av,cm,lev,ie,la,g,t,y,s0,s1,s4,s5,high.eq]
         ·rcases splitGap53 U (by decide) (57) with s6|s6
          ·linarith only[A,B,F,I,J,N,R,V,W,y1,ut,lev,hg,t,y,s2,s5,s6,high.eq]
          ·linarith only[A,B,F,I,J,K,N,R,V,ut,av,lev,la,t,y,s1,s4,s6,high.eq]
      ·linarith only[A,B,F,I,J,K,N,R,V,y1,ut,av,lev,la,t,y,s0,s22,high.eq]
      ·linarith only[A,B,F,J,K,N,R,V,ut,av,lev,lm,la,t,y,s0,s21,s22,high.w2]
      ·linarith only[A,B,F,J,K,N,R,V,ut,av,lev,lm,la,t,y,s0,s21,s22,high.w2]
     ·have s16:1≤e:=by have:=M;omega
      rcases splitGap53 U (by decide) (57) with s2|s2
      ·linarith only[A,B,F,I,J,M,N,R,ut,av,lev,hg,la,t,y,s11,s13,s2,high.eq]
      ·linarith only[A,B,D,F,J,M,S,V,uv,cm,lev,ie,g,t,y,s11,s16,s2,high.eq]
   ·linarith only[A,D,I,J,K,N,R,ut,av,lev,hg,lm,la,t,l,x,y,high.eq,high.w2]
   ·rcases y0 with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 h.modT (by decide) (12) with s1|s1
     ·rcases splitGap53 h.modT (by decide) (2) with s2|s2
      ·rcases splitGap53 U (by decide) (44) with s3|s3
       ·linarith only[A,F,I,J,M,N,Q,R,W,ut,av,lev,hg,la,t,x,y,s3,high.eq]
       ·linarith only[A,F,I,J,K,M,N,R,V,ut,av,lev,la,t,x,y,s0,s3,high.eq]
      ·linarith only[A,F,I,J,K,N,Q,R,av,lev,hg,lm,la,t,x,y,s2,high.eq,high.w2]
     ·linarith only[A,D,F,I,J,K,N,ut,av,cm,lev,lm,la,t,x,y,s1,high.eq,high.w2]
    ·have s06:1≤e:=by have:=M;omega
     linarith only[A,F,I,J,K,M,N,R,ut,av,lev,hg,la,t,x,y,s01,s03,high.eq]
   ·rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·linarith only[A,B,I,J,K,Q,S,y1,av,cm,lev,lm,g,t,l,y,s01,high.w2,high.w5]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[B,J,Q,S,y1,ut,av,cm,lev,g,t,l,y,s01,s02,s03,high.eq,high.w2,high.w5]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[B,I,J,S,y1,ut,av,cm,lev,g,t,l,y,s02,s03,s11,high.eq,high.w2,high.w5]
    ·rcases y0 with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (42) with s2|s2
      ·linarith only[B,D,I,J,S,ut,av,cm,lev,lm,g,t,l,y,s03,s2,high.eq,high.w2,high.w5]
      ·linarith only[B,I,J,M,S,ut,av,cm,lev,lm,g,t,l,y,s0,s03,s1,s2,high.w5]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[B,I,J,M,S,ut,av,cm,lev,g,t,l,y,s03,s1,s11,high.eq,high.w2,high.w5]
    ·linarith only[A,B,J,Q,S,y1,ut,av,cm,lev,lm,la,g,t,l,y,s03,high.w2,high.w5]
    ·linarith only[A,B,J,Q,S,y1,ut,av,cm,lev,lm,la,g,t,l,y,s03,high.w2,high.w5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[A,B,F,I,J,K,N,V,av,cm,lev,lm,la,g,t,y7,s01,high.w2,high.w5]
     ·linarith only[A,B,D,F,J,K,Q,av,cm,lev,la,g,t,y7,s02,s03,high.eq,high.w2,high.w5]
     ·linarith only[A,B,F,I,J,K,S,ut,av,cm,lev,lm,la,g,t,y7,s03,high.w2,high.w5]
     ·linarith only[A,B,D,F,J,ut,av,cm,lev,lm,la,g,t,y7,s02,s03,s04,high.w2,high.w5]
     ·linarith only[A,B,D,F,J,K,ut,av,cm,lev,lm,la,g,t,y7,s02,s03,high.w2,high.w5]
    ·linarith only[A,B,F,I,J,K,Q,S,y1,ut,av,cm,lev,lm,g,y,ge8,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases y2 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,F,I,J,N,V,ut,av,lev,lm,la,g,cg,y,s01,s1,high.eq,high.w2]
    ·linarith only[A,B,I,J,N,V,ut,av,lev,lm,la,g,cg,y,s0,s01,s1,s12,high.eq]
    ·linarith only[A,B,F,I,J,K,Q,S,av,lev,lm,g,cg,y,s01,s1,high.eq,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,I,J,K,N,av,lev,lm,la,g,cg,y,s02,s1,high.eq,high.w2]
    ·linarith only[A,B,D,I,J,K,N,av,lev,lm,la,g,cg,y,s02,s1,s12,high.eq,high.w2]
    ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases step53 e 0 with s3|s3
      ·rcases splitGap53 U (by decide) (85) with s4|s4
       ·linarith only[B,D,F,J,S,ut,av,lev,la,g,cg,y,s02,s03,s1,s3,high.eq,high.w2,high.w5]
       ·linarith only[B,D,F,J,S,ut,av,la,g,cg,y,s02,s03,s1,s3,s4,high.eq,high.w2,high.w5]
      ·rcases splitGap53 U (by decide) (84) with s4|s4
       ·linarith only[B,F,J,Q,S,y1,ut,av,lev,g,cg,y,s01,s02,s03,s1,s4,high.eq,high.w2]
       ·linarith only[B,F,J,Q,S,ut,av,lev,lm,g,cg,y,s01,s02,s03,s1,s4,high.eq,high.w2]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[A,B,F,J,S,y1,ut,av,lev,g,cg,y,s02,s03,s1,s21,high.eq,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,I,J,K,N,ut,av,lev,lm,la,g,cg,y,s1,high.eq,high.w2]
    ·linarith only[A,B,D,I,J,K,N,ut,av,lev,lm,la,g,cg,y,s1,s12,high.eq,high.w2]
    ·rcases y0 with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (84) with s3|s3
      ·linarith only[B,D,F,I,J,M,S,ut,av,lev,lm,g,cg,y,s03,s1,s3,high.w2,high.w5]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[B,F,J,K,M,S,ut,uv,lev,lm,g,cg,y,s03,s1,s2,s4,high.w2,high.w5]
       ·rcases step53 a (0) with s5|s5
        ·linarith only[B,F,I,J,M,S,ut,av,lev,lm,g,cg,y,s03,s1,s2,s3,s5,high.eq]
        ·rcases splitGap53 U (by decide) (85) with s6|s6
         ·linarith only[B,F,I,J,S,ut,lev,lm,g,cg,y,s0,s01,s03,s1,s2,s5,s6,high.eq]
         ·linarith only[B,F,I,J,M,S,ut,lev,lm,g,cg,y,s0,s03,s1,s2,s6,high.w2,high.w5]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[B,F,I,J,M,S,ut,lev,g,cg,y,s03,s1,s2,s21,s25,high.eq,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,J,N,V,y1,av,lev,lm,la,g,cg,y,s01,s02,s1,high.w2]
    ·linarith only[A,B,D,J,N,V,y1,av,lev,lm,la,g,cg,y,s01,s02,s1,s12,high.w2]
    ·linarith only[A,B,F,J,Q,S,y1,ut,av,lev,lm,la,g,cg,y,s03,s1,high.w2,high.w5]
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·linarith only[A,B,D,F,J,N,V,y1,av,lev,lm,la,g,cg,y,s01,s02,s1,high.w2]
    ·linarith only[A,B,D,J,N,V,y1,av,lev,lm,la,g,cg,y,s01,s02,s1,s12,high.w2]
    ·linarith only[A,B,F,J,Q,S,y1,ut,av,lev,lm,la,g,cg,y,s03,s1,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[A,B,D,F,I,J,K,N,ut,av,lev,lm,la,g,cg,y,s0,high.eq,high.w2]
   ·linarith only[A,D,I,J,K,N,ut,av,lev,lm,la,lb,cg,y,s0,s02,s03,high.eq,high.w2]
   ·linarith only[A,B,D,F,I,J,K,N,ut,av,lev,lm,la,g,cg,y,s0,high.w2,high.w5]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[A,B,D,F,I,J,K,N,ut,av,lev,lm,la,lb,g,cg,y,high.eq,high.w2]
