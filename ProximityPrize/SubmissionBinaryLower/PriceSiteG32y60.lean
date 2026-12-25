import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rG32y60p4:Rules53 .g 32 ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩:=by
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
  ·linarith only[lev,h.q.hi,h.bi,D,A,un,yn,F,h.cz,I,J,ezr,erz,kz,t,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,D,A,uv,yn,F,h.cz,I,J,ezr,erz,kz,t,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,D,A,uv,yn,F,h.cz,I,J,ezr,erz,kz,t,y,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.he.2,A,yn,F,h.cz,I,J,ez,ezr,erz,kz,kwz,t,y]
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
   ·linarith only[lev,J,N,h.q.hK,B,K,A,un,uv,yn,h.q.hc,M,D,I,hg,her,y,s0]
   ·linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,ue,yn,h.q.hc,M,D,I,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,J,N,re,K,A,uv,yn,cm,M,D,her,t,y,x,h.oddLimit,s0]
    ·rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
     ·linarith only[lev,F,J,N,B,K,A,un,av,yn,h.q.hc,M,D,hg,t,y,x,s0,s1]
     ·linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,av,yn,cm,M,D,t,y,x,s0,s1]
   ·linarith only[lev,F,J,B,K,A,un,uv,yn,cm,M,D,I,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,F,J,B,K,A,un,uv,yn,cm,M,D,I,ef,gr,her,y2,l]
   ·linarith only[lev,F,J,B,K,A,un,uv,ue,yn,cm,M,D,I,gr,her,z3,y]
  ·linarith only[lev,F,J,B,K,A,un,uv,ue,yn,cm,M,D,I,ef,gr,her,y]
  ·linarith only[lev,F,J,N,B,K,A,uv,yn,cm,M,D,I,ef,gr,her,t,y]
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
   ·rcases nu with s0|s0
    ·linarith only[lev,D,I,F,Q,B,J,A,uv,yn,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,F,B,J,A,un,uv,yn,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,I,Q,B,J,A,uv,ue,yn,N,K,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,D,I,F,B,J,A,uv,yn,N,K,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,I,Q,B,J,A,uv,ue,yn,cm,K,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,D,I,F,B,J,A,uv,yn,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,re,J,ut,av,ue,yn,ay,cm,K,ie,hk,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,D,I,B,J,ut,uv,yn,cm,K,hs,rv,l,x,y,g,s07,s1]
     ·linarith only[lev,D,I,B,J,A,un,uv,yn,cm,K,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,F,Q,B,J,A,un,uv,yn,N,K,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,I,B,J,A,un,uv,yn,cm,K,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.he.2
  have B:=h.q.hL
  have D:=h.q.hX
  have F:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.so
  have R:=h.b0
  have S:=h.vCases
  have U:=h.q.hp
  have V:=h.mains60
  have W:=h.q.ha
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
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,B,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,R,K,A,Q,I,uv,ay,M,J,D,hg,high.eq,hw,high.w2,la,y,t,l]
   ·rcases splitGap53 U (by decide) (13) with s0|s0
    ·linarith only[lev,R,K,A,Q,ut,uv,av,yn,M,J,B,D,hg,high.eq,la,y,t,s0]
    ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·linarith only[lev,F,R,K,A,Q,uv,ay,M,J,B,D,hg,high.eq,la,y,t,s0,s1,s2]
      ·linarith only[lev,R,A,Q,av,yn,ay,M,J,B,D,hg,high.eq,la,y,t,s0,s1,s21]
     ·rcases splitGap53 U (by decide) (14) with s2|s2
      ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,R,Q,ut,av,yn,ay,M,J,B,D,hg,high.eq,la,y,t,s0,s1,s3]
       ·have s36:1≤e:=by have:=F;omega
        linarith only[lev,R,K,A,I,uv,yn,M,J,B,D,hg,high.eq,la,y,t,s2,s31,s33]
      ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,F,R,Q,I,uv,yn,M,J,B,D,ie,high.eq,high.w2,la,y,t,s2,s3]
       ·have s36:1≤e:=by have:=F;omega
        linarith only[lev,F,Q,I,un,uv,ay,cm,J,B,D,ie,high.eq,la,g,y,t,s2,s31]
     ·linarith only[lev,F,R,K,A,Q,I,uv,ay,M,J,B,D,hg,high.eq,la,y,t,s0,s12]
     ·linarith only[lev,R,Q,I,uv,yn,M,J,B,D,hg,ie,high.eq,high.w2,la,y,t,s0,s11]
     ·linarith only[lev,R,Q,I,uv,yn,M,J,B,D,hg,ie,high.eq,high.w2,la,y,t,s0,s11]
   ·linarith only[lev,R,K,A,Q,I,un,uv,ay,M,J,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 U (by decide) (10) with s0|s0
    ·linarith only[lev,R,K,W,A,Q,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0]
    ·rcases step53 e 0 with s1|s1
     ·linarith only[lev,F,R,Q,I,uv,av,yn,M,J,B,hg,ie,high.eq,la,y,t,x,s0,s1]
     ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases V high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩
       ·rcases h.uCases with s4|⟨s40,s41,s42,s43,s44⟩
        ·linarith only[lev,F,R,Q,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s3,s4]
        ·linarith only[lev,F,N,A,Q,uv,ay,M,J,B,high.eq,la,y,t,x,s0,s2,s3,s42]
       ·linarith only[lev,F,R,Q,ut,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s3]
       ·linarith only[lev,F,R,Q,ut,av,yn,M,J,B,high.eq,la,y,t,x,s0,s2,s3,s32]
       ·linarith only[lev,F,Q,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0,s1,s2,s31]
       ·linarith only[lev,F,Q,ut,av,yn,M,J,B,hg,high.eq,la,y,t,x,s0,s1,s2,s31]
      ·have s26:1≤e:=by have:=F;omega
       rcases splitGap53 U (by decide) (11) with s3|s3
       ·linarith only[lev,R,K,A,I,uv,yn,M,J,B,hg,high.eq,la,y,t,x,s21,s23,s3]
       ·linarith only[lev,F,Q,I,un,uv,ay,cm,J,B,ie,high.eq,la,g,y,t,x,s21,s3]
   ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,F,N,A,Q,uv,ay,cm,J,D,high.w2,high.w5,la,g,y,t,l,s0,s1]
     ·linarith only[lev,N,K,A,av,yn,cm,J,D,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s11]
    ·rcases step53 b 0 with s1|s1
     ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only[lev,N,ut,av,yn,cm,J,D,high.eq,high.w2,high.w5,g,y,t,l,s01,s02,s1,s2]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,N,A,ut,ay,cm,J,D,high.eq,high.w2,g,y,t,l,s02,s2,s21,s25]
     ·linarith only[lev,N,K,ut,av,yn,ay,cm,J,D,high.eq,high.w2,g,y,t,l,s0,s02,s1]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,N,A,ut,av,yn,cm,J,D,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·have s16:1≤e:=by have:=F;omega
      linarith only[lev,F,N,A,ut,ay,cm,J,D,high.eq,high.w2,high.w5,g,y,t,l,s1,s11,s15]
    ·linarith only[lev,F,N,ut,ay,cm,J,D,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s02]
    ·linarith only[lev,F,N,ut,ay,cm,J,D,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩
      ·linarith only[lev,F,N,K,A,uv,ay,cm,J,B,D,high.eq,high.w2,high.w5,g,y7,eq7,s0,s1]
      ·linarith only[lev,N,K,A,av,yn,cm,J,B,D,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s11]
     ·linarith only[lev,F,N,A,ut,uv,av,ay,cm,J,B,D,high.eq,high.w2,g,y7,eq7,s0,s02]
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·linarith only[lev,N,A,ut,av,yn,cm,J,B,D,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·have s16:1≤e:=by have:=F;omega
       linarith only[lev,F,N,A,ut,ay,cm,J,B,D,high.eq,high.w2,high.w5,g,y7,eq7,s1,s11,s15]
     ·linarith only[lev,N,K,ut,ay,cm,J,B,D,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
     ·linarith only[lev,N,K,ut,ay,cm,J,B,D,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s02]
    ·linarith only[lev,F,N,A,Q,I,un,uv,ay,cm,J,B,D,high.eq,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,B,D,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,D,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only[lev,F,R,A,Q,uv,ay,J,B,D,high.eq,high.w2,lm,la,cg,y,s0,s1,s2]
     ·rcases splitGap53 U (by decide) (20) with s3|s3
      ·linarith only[lev,N,K,W,A,av,yn,J,B,D,high.w2,high.w5,lm,la,cg,y,s0,s1,s3]
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,N,av,ay,J,B,D,ie,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s21,s4]
       ·rcases h.uCases with s5|⟨s50,s51,s52,s53,s54⟩
        ·linarith only[lev,N,A,av,yn,J,B,D,high.eq,high.w2,lm,g,cg,y,s0,s1,s21,s3,s5]
        ·linarith only[lev,N,K,uv,ay,J,B,D,ie,high.eq,high.w5,lm,g,cg,y,s0,s1,s21,s52]
    ·rcases splitGap53 U (by decide) (20) with s2|s2
     ·linarith only[lev,N,K,W,I,av,yn,J,B,D,high.eq,high.w2,lm,la,cg,y,s0,s12,s2]
     ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,F,N,ut,yn,J,B,D,high.eq,high.w2,g,cg,y,s0,s1,s11,s12,s3,s4]
       ·linarith only[lev,N,ut,av,yn,J,B,D,ie,high.eq,high.w2,g,cg,y,s0,s12,s2,s3,s4]
      ·have s36:1≤e:=by have:=F;omega
       rcases splitGap53 U (by decide) (21) with s4|s4
       ·linarith only[lev,N,K,ut,av,yn,J,B,D,high.w2,g,cg,y,s0,s12,s3,s31,s33,s4]
       ·linarith only[lev,F,N,ut,uv,ay,J,B,D,high.eq,high.w2,g,cg,y,s0,s12,s31,s35,s4]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (20) with s3|s3
      ·linarith only[lev,N,K,W,A,ut,av,yn,J,B,D,high.w2,high.w5,lm,la,cg,y,s0,s3]
      ·linarith only[lev,N,ut,av,yn,J,B,D,high.eq,high.w2,lm,g,cg,y,s0,s1,s11,s2,s3]
     ·have s26:1≤e:=by have:=F;omega
      linarith only[lev,F,N,A,ut,ay,J,B,D,high.eq,high.w2,g,cg,y,s0,s12,s2,s21,s25]
    ·linarith only[lev,F,N,ut,ay,J,B,D,ie,high.eq,high.w2,lm,g,cg,y,s0,s1,s11,s12]
    ·linarith only[lev,F,N,ut,ay,J,B,D,ie,high.eq,high.w2,lm,g,cg,y,s0,s1,s11,s12]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,F,R,K,A,Q,I,uv,ay,J,B,D,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,R,A,Q,ut,uv,av,yn,J,high.eq,high.w2,lm,la,cg,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=F;omega
     linarith only[lev,F,N,A,ut,uv,ay,cm,J,high.eq,high.w2,la,g,y,s0,s02,s03,s11,s15]
   ·linarith only[lev,F,N,A,Q,ut,uv,ay,cm,J,B,D,high.eq,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,F,R,A,Q,I,uv,ue,ay,J,B,D,high.eq,hw,high.w2,la,g,cg,y]
private theorem many32 {H G c t L xT:ℤ}
 (b:G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤G∧4*H≤c))
 (hh:16≤H) (lo:2*H≤G)
 (two:G=2*H → 4*t≤9*H∨(4*t=10*H∧0≤L)∨11*H≤4*t)
 (three:G=3*H → 4*t≤15*H∨(4*t=16*H∧0≤L∧ -H≤xT)∨17*H≤4*t):
 (G=2*H∧c=G∧4*t≤9*H)∨(G=2*H∧c=G∧4*t=10*H∧0≤L)∨(G=2*H∧c=G∧11*H≤4*t)∨
 (G=3*H∧2*G≤3*c∧4*t≤15*H)∨(G=3*H∧2*G≤3*c∧4*t=16*H∧0≤L∧ -H≤xT)∨(G=3*H∧2*G≤3*c∧17*H≤4*t)∨
 (4*H≤G∧4*H≤c):=by
 rcases b with b|⟨g,h⟩|⟨g,h⟩|h
 ·omega
 ·rcases two g with a|⟨a,l⟩|a
  ·exact .inl ⟨g,h,a⟩
  ·exact .inr (.inl ⟨g,h,a,l⟩)
  ·exact .inr (.inr (.inl ⟨g,h,a⟩))
 ·right;right;right
  rcases three g with a|⟨a,l,x⟩|a
  ·exact .inl ⟨g,h,a⟩
  ·exact .inr (.inl ⟨g,h,a,l,x⟩)
  ·exact .inr (.inr (.inl ⟨g,h,a⟩))
 ·right;right;right;right;right;right;exact h

private theorem yz32_psi {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .psi) H t z L xT yW):
  (t=0 → 0≤yW) ∧
  (4*t=H → -3*H≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → 4*H+24*(t)≤yW):=by
 simp only[Zero,TSpec62,psiSpec] at w
 omega
private theorem yf32_psi {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .psi).low*H+(TSpec62 .psi).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H+4*(t)≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,psiSpec] at w
 omega
private theorem yn32_psi {H G a r w i v L xT yW:ℤ} (hh:16≤H)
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
private theorem ym32_psi {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .psi) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → -4*H≤yW) ∧
  (4*t=4*H → -2*H≤yW) ∧
  (4*t=5*H → 0≤yW) ∧
  (4*t=6*H → -3*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,psiSpec] at w
 omega

private theorem yz32_aux {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .aux) H t z L xT yW):
  (t=0 → -6*z≤yW) ∧
  (4*t=H → -4*H-2*z≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → -2*H+8*(t)-2*z≤yW):=by
 simp only[Zero,TSpec62,auxSpec] at w
 omega
private theorem yf32_aux {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .aux).low*H+(TSpec62 .aux).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,auxSpec] at w
 omega
private theorem yn32_aux {H G a r w i v L xT yW:ℤ} (hh:16≤H)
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
private theorem ym32_aux {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .aux) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → 0≤yW) ∧
  (4*t=4*H → 3*H≤yW) ∧
  (4*t=5*H → -2*H≤yW) ∧
  (4*t=6*H → -6*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,auxSpec] at w
 omega

private theorem ym32_skip {H t L xT yW:ℤ} (hh:16≤H) (w:Main (TSpec62 .skip) H t L xT yW)
  (eq:4*t=6*H):False:=by
 norm_num[Main,TSpec62,skipSpec] at w
 omega
private theorem boost32_psi {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .psi) G H a r w i L xT yW) (g:G=H):
 (H≤2*(r+i) ∨ 6*H≤yW) ∧ -4*H≤yW:=by
 obtain ⟨M,choice,_,_,_,_,one⟩:=f
 specialize one g
 simp only[TSpec62,psiSpec] at one
 omega
private theorem boost32_aux {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .aux) G H a r w i L xT yW) (g:G=H):
 (H≤2*(r+i) ∨ 15*H≤yW) ∧ -2*H≤yW:=by
 obtain ⟨M,choice,_,_,_,_,one⟩:=f
 specialize one g
 simp only[TSpec62,auxSpec] at one
 omega
theorem rG32y62p6:Rules53 .g 32 ⟨5643263,5643263,-5622896,1441668,3363116,-3371433,-1101595,0,339421,8176175,100000,575000,-1851189,0,216450,13712,104917⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.floor,h.limit,un,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.hr,h.pay.pos,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.pos,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,ut,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h3]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.pay.pos,ut,lev,erz,az,h.q.hL,h.q.hX,t,y,s0h0,s0h3]
   ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
    ·rcases h.noGPay with s2h0|⟨s2h0,s2h1⟩|s2h0
     ·rcases step53 k (7) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s3h0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,lev,ez,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s2h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,lev,erz,kz,h.q.hL,h.q.hX,y,s0h0,s1h0,s2h0]
     ·rcases step53 e (0) with s3h0|s3h0
      ·rcases step53 w (0) with s4h0|s4h0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5h0|s5h0
        ·rcases h.neg hz with s6h0|⟨s6h0,s6h1⟩
         ·linarith only[h.q.hc,h.q.hr,h.limit,ut,ay,lev,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s3h0,s5h0,s6h0]
         ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.limit,ut,lev,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0,s6h0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.oddLimit,ut,lev,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0,s4h0,s5h0]
       ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.limit,ut,lev,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s3h0,s4h0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s2h0,s3h0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pole.1,un,rb,lev,ez,ezr,h.q.hL,h.q.hX,t,y,s0h3,s1h0,s1h1]
   ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
    ·rcases h.noGPay with s2h0|⟨s2h0,s2h1⟩|s2h0
     ·linarith only[h.q.hc,h.q.hr,h.pay.pos,h.limit,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,lev,kz,h.q.hL,h.q.hX,t,y,s0h0,s1h0,s2h0]
     ·rcases step53 e (0) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s2h0,s3h0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pole.1,un,uv,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h3,s1h1]
  ·rcases h.fix with s0h0|⟨s0h0,s0h1,s0h2⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,re,ut,rb,lev,erz,az,h.q.hL,h.q.hX,t,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,ur,erz,h.q.hL,h.q.hX,t,y,s0h2]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,h.pay.floor,h.limit,un,rb,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,uk,lev,ezr,kwz,h.q.hL,h.q.hX,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw alt par cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨co,rg,re2,lb⟩:=h.outside hg hw alt
  obtain ⟨cg,sx⟩:=cost
  change Far45 _ _ _ at cg
  rcases cg with ⟨t,y⟩|⟨t,y⟩|⟨t,t1,y⟩|⟨t,t1,y⟩|⟨t,y⟩
  ·rcases alt with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hK,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,lev,hg,ie,h.q.hL,h.q.hX,re2,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,lev,hg,h.q.hL,h.q.hX,re2,y,s0h0]
  ·rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
   ·have yx:=sx g t
    rcases alt with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,h.q.hL,co,t,y,yx,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,h.q.hL,rg,t,y,yx,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,t,y,g]
  ·rcases par with s0h0|⟨s0h0,s0h1⟩|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,t,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,um,uv,lev,h.q.hX,co,rg,re2,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,y,s0h0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,hw,rg,re2,t,y]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,hw,rg,re2,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie kw hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v+e≤r:=by have:=h.q.hp;have:=h.q.hv;have:=h.q.he;by_cases qv:v=1<;>[have:=hv qv;skip]<;>omega
  obtain ⟨M,choice,mm1,mm2,top,many,one⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have sel:=one g
   simp only[Mode53.spec,gSpec45] at sel
   rcases sel with ⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,ll,xx,y⟩|⟨ll,xx,y⟩
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,kw,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hK,h.pay.pos,h.pay.pole.1,h.limit,uv,lev,hg,hs,rv,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,hg,kw,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,t,xx,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,kw,rv,g,ll,xx,y]
  ·have y:=many (by clear * - g lev;omega)
   simp only[Mode53.spec,gSpec45] at y
   rcases choice with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,kw,hL,hX,g,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,kw,mm1,mm2,g,y,s0h0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨many,two,three,simple,seven⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have one:=simple g
   simp only[Mode53.spec,Main,gSpec45] at one
   rcases one with ⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y⟩|⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,high.eq,t,ll,xx,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,uv,av,lev,hg,hw,high.eq,la,h.q.hL,t,xx,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,uv,av,lev,hg,high.eq,lm,la,h.q.hX,t,ll,y]
   ·rcases splitGap53 h.q.hp (by decide) (14) with s0h0|s0h0
    ·rcases step53 e (0) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,av,lev,hg,ie,high.eq,la,h.q.hL,h.q.hX,t,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,lm,la,h.q.hL,h.q.hX,t,y,s1h0]
    ·rcases h.uCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,ie,high.eq,h.q.hL,h.q.hX,g,t,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,h.q.hL,h.q.hX,t,y,s1h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,high.eq,lm,la,t,ll,xx,y]
   ·rcases step53 w (41) with s0h0|s0h0
    ·rcases splitGap53 h.q.hp (by decide) (11) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,lev,hg,high.eq,h.q.hL,t,xx,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,lev,ie,high.eq,h.q.hL,g,t,xx,y,s0h0,s1h0]
    ·rcases splitGap53 h.q.hp (by decide) (11) with s1h0|s1h0
     ·rcases step53 e (0) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,av,lev,hg,ie,high.eq,la,h.q.hL,t,xx,y,s0h0,s1h0,s2h0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,la,h.q.hL,t,xx,y,s2h0,s3h0]
       ·rcases h.fix with s4h0|⟨s4h0,s4h1,s4h2⟩
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,ut,lev,h.q.hL,g,t,xx,y,s0h0,s2h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,av,lev,high.eq,h.q.hL,g,t,xx,y,s2h0,s3h0,s4h0,s4h1]
     ·rcases step53 k (21) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,lev,ie,high.eq,h.q.hL,g,t,xx,y,s1h0,s2h0]
      ·rcases h.fix with s3h0|⟨s3h0,s3h1,s3h2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,lev,ie,h.q.hL,g,t,xx,y,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,av,lev,high.eq,h.q.hL,g,t,xx,y,s1h0,s2h0,s3h0,s3h1,s3h2]
   ·rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
    ·rcases step53 k (26) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,av,lev,ie,high.eq,high.w2,high.w5,lm,h.q.hX,g,t,ll,y,s0h1,s1h0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,av,lev,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s2h0]
      ·rcases h.uCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4⟩
       ·rcases splitGap53 h.modT (by decide) (2) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.he.1,h.pay.pos,lev,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s2h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,lev,ie,high.eq,h.q.hX,g,t,ll,y,s0h0,s1h0,s2h0,s3h0,s4h0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pos,av,lev,hg,high.eq,high.w5,h.q.hX,t,ll,y,s0h1,s1h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.1,h.pay.pos,h.pay.floor,uv,lev,high.eq,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s3h0,s4h0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.he.1,h.q.ha,ut,lev,ie,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h0,s0h3,s1h0]
     ·rcases step53 p (79) with s2h0|s2h0
      ·rcases h.vCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4,s3h5⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,lev,high.eq,h.q.hX,g,t,ll,y,s0h0,s0h1,s0h3,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,lev,ie,high.eq,high.w2,h.q.hX,g,t,ll,y,s0h1,s0h3,s3h0,s3h1,s3h5]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,lev,ie,high.eq,high.w2,h.q.hX,g,t,ll,y,s0h0,s0h1,s1h0,s2h0]
    ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,ut,lev,high.eq,high.w5,lm,h.q.hX,g,t,ll,y,s0h0,s0h1,s0h3,s1h0]
     ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,lev,ie,high.eq,high.w2,high.w5,h.q.hX,g,t,ll,y,s0h3,s1h0,s1h1,s1h5]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,ut,lev,ie,high.eq,lm,h.q.hX,g,t,ll,y,s0h0,s0h3,s0h4]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pole.1,ut,uv,lev,ie,high.eq,high.w5,h.q.hX,g,t,ll,y,s0h3,s0h4]
   ·rcases seven g t with ⟨t7,y7⟩|t8
    ·change -8*H≤yT at y7
     rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,uv,av,lev,ie,high.w2,high.w5,h.q.hL,h.q.hX,g,t,y7,s0h1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pole.1,un,uv,lev,ie,high.eq,h.q.hL,h.q.hX,g,t,y7,s0h1,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,ut,lev,high.w2,high.w5,lm,h.q.hL,h.q.hX,g,t,y7,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.w5,lm,h.q.hL,h.q.hX,g,t,y7,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,un,uv,lev,high.eq,high.w5,h.q.hL,h.q.hX,g,t,y7,s0h3,s0h4]
    ·rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,un,uv,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h0,s0h1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s0h3]
  ·have y:=many g
   simp only[Mode53.spec,gSpec45] at y
   rcases h.bucket hg with s0h0|⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,lev,high.eq,h.q.hL,h.q.hX,g,y,s0h0]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (10) with s1h0|s1h0
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,lev,high.eq,high.w5,h.q.hL,h.q.hX,g,y,s0h1,s1h0]
    ·linarith only[h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,un,av,lev,ie,high.eq,high.w5,lm,h.q.hL,h.q.hX,y,s0h0,s0h1,s1h0]
   ·rcases many32 (h.bucket hg) h.q.hH g two three with ⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2,s1h3⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩|⟨s1h0,s1h1,s1h2⟩|⟨s1h0,s1h1⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,lev,high.eq,h.q.hL,h.q.hX,y,s0h0,s1h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,uk,lev,high.eq,h.q.hX,y,s0h0,s1h0,s1h2,s1h3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,lev,high.eq,h.q.hL,h.q.hX,y,s0h0,s1h0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,cm,lev,high.eq,lm,h.q.hL,h.q.hX,y,s0h0,s1h2]
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,cm,ie,lm,y,s0h0,s1h2,s1h3,s1h4]
    ·linarith only[h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,un,uv,av,cm,lev,ie,high.eq,lm,h.q.hL,h.q.hX,y,s0h0,s1h2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,h.limit,un,uv,uk,lev,high.eq,h.q.hL,h.q.hX,y,s0h0,s1h0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,cm,lev,high.eq,high.w2,high.w5,la,h.q.hL,h.q.hX,y,s0h0,s0h1]

theorem rG32y62p7:Rules53 .g 32 ⟨5826126,5826126,-6570735,1880284,3574810,-5455094,-1346598,0,316768,7683664,100000,574967,-1921018,0,184546,56919,112453⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,un,ezr,erz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.limit,un,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.hr,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.pos,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.limit,re,ut,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h2,s0h3]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·rcases step53 i (0) with s2h0|s2h0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hr,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.limit,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,uv,lev,erz,kz,h.q.hL,h.q.hX,y,s0h0,s1h0]
    ·rcases step53 i (0) with s2h0|s2h0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.limit,re,un,ay,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h3,s3h0]
      ·rcases step53 a (2) with s4h0|s4h0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.oddLimit,ut,lev,ez,ezr,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s3h0,s4h0]
       ·rcases step53 p (88) with s5h0|s5h0
        ·rcases splitGap53 h.q.hp (by decide) (0) with s6h0|s6h0
         ·linarith only[h.q.hc,h.q.hv.1,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s1h0,s2h0,s4h0,s5h0,s6h0]
         ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,h.limit,ut,lev,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s6h0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.oddLimit,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s3h0,s5h0]
     ·linarith only[h.q.hc,h.q.hv.2,h.limit,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0]
   ·rcases h.noGPay with s1h0|⟨s1h0,s1h1⟩|s1h0
    ·linarith only[h.q.hc,h.q.hr,h.pay.floor,h.limit,ut,ue,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hr,h.pay.pos,ut,uv,lev,kz,h.q.hL,h.q.hX,t,y,s0h0,s1h0]
    ·rcases step53 e (0) with s2h0|s2h0
     ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.pay.pole.1,h.limit,ut,lev,ezr,erz,h.q.hL,h.q.hX,t,y,s0h3,s1h0,s2h0]
     ·rcases step53 a (2) with s3h0|s3h0
      ·linarith only[h.q.hc,h.q.hv.1,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s3h0]
      ·rcases step53 p (88) with s4h0|s4h0
       ·rcases splitGap53 h.q.hp (by decide) (0) with s5h0|s5h0
        ·linarith only[h.q.hc,h.q.hv.1,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s0h3,s1h0,s2h0,s5h0]
       ·linarith only[h.q.hc,h.q.hi,re,ut,lev,ez,erz,h.q.hL,h.q.hX,t,y,s0h0,s2h0,s4h0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,h.pay.floor,h.limit,un,rb,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,un,lev,ezr,erz,az,h.q.hL,h.q.hX,t,y]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uv,lev,ez,ezr,kwz,h.q.hL,h.q.hX,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw alt par cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨co,rg,re2,lb⟩:=h.outside hg hw alt
  obtain ⟨cg,sx⟩:=cost
  change Far45 _ _ _ at cg
  rcases cg with ⟨t,y⟩|⟨t,y⟩|⟨t,t1,y⟩|⟨t,t1,y⟩|⟨t,y⟩
  ·rcases alt with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hK,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,lev,hg,h.q.hL,h.q.hX,re2,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.q.hK,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,lev,hg,h.q.hL,h.q.hX,re2,y,s0h0]
  ·rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
   ·have yx:=sx g t
    rcases alt with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,hg,h.q.hL,co,lb,t,y,yx,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,h.q.hL,rg,t,y,yx,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,t,y,g]
  ·rcases par with s0h0|⟨s0h0,s0h1⟩|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,t,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,um,uv,lev,h.q.hX,co,rg,re2,t,y,s0h1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,co,rg,re2,y,s0h0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,hw,rg,re2,t,y]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,h.q.hL,h.q.hX,hw,rg,re2,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie kw hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v+e≤r:=by have:=h.q.hp;have:=h.q.hv;have:=h.q.he;by_cases qv:v=1<;>[have:=hv qv;skip]<;>omega
  obtain ⟨M,choice,mm1,mm2,top,many,one⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have sel:=one g
   simp only[Mode53.spec,gSpec45] at sel
   rcases sel with ⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,ll,xx,y⟩|⟨ll,xx,y⟩
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,kw,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hK,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,av,lev,hg,ie,hs,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,mm2,t,y,s0h0]
   ·rcases choice with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,lev,hg,kw,mm1,mm2,t,y,s0h0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,kw,mm1,t,xx,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,ur,kw,rv,g,ll,xx,y]
  ·have y:=many (by clear * - g lev;omega)
   simp only[Mode53.spec,gSpec45] at y
   rcases choice with s0h0|s0h0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,lev,kw,hL,hX,g,y,s0h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,kw,mm1,mm2,g,y,s0h0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨many,two,three,simple,seven⟩:=cost
  rcases (show G=H ∨ 2*H≤G by rcases h.bucket hg with x|x|x|x<;>clear * - x lev<;>omega) with g|g
  ·have one:=simple g
   simp only[Mode53.spec,Main,gSpec45] at one
   rcases one with ⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y⟩|⟨t,y⟩|⟨t,ll,xx,y⟩|⟨t,xx,y⟩|⟨t,ll,y,_⟩|⟨t,y⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,lev,hg,high.eq,t,ll,xx,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,hg,high.eq,lm,la,h.q.hL,t,xx,y]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,uv,lev,hg,high.eq,lm,la,h.q.hX,t,ll,y]
   ·rcases step53 w (35) with s0h0|s0h0
    ·rcases splitGap53 h.q.hp (by decide) (14) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,un,av,lev,hg,high.eq,la,h.q.hL,h.q.hX,t,y,s0h0,s1h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,lev,ie,high.eq,h.q.hL,h.q.hX,g,t,y,s0h0,s1h0]
    ·rcases h.uCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
     ·rcases step53 a (0) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,h.pay.pole.1,lev,ie,high.eq,la,h.q.hL,h.q.hX,g,t,y,s0h0,s1h0,s2h0]
      ·rcases splitGap53 h.q.hp (by decide) (14) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,hg,ie,high.eq,la,h.q.hL,h.q.hX,t,y,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,high.eq,la,h.q.hL,h.q.hX,g,t,y,s0h0,s1h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,av,lev,hg,high.eq,h.q.hL,h.q.hX,t,y,s1h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,ie,high.eq,lm,la,t,ll,xx,y]
   ·rcases step53 w (41) with s0h0|s0h0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,lev,hg,ie,high.eq,h.q.hL,t,xx,y,s0h0]
    ·rcases h.uCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,lev,hg,ie,high.eq,la,h.q.hL,t,xx,y,s1h0,s2h0]
      ·rcases step53 e (0) with s3h0|s3h0
       ·rcases splitGap53 h.q.hp (by decide) (11) with s4h0|s4h0
        ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,lev,hg,ie,high.eq,la,h.q.hL,t,xx,y,s0h0,s1h0,s3h0,s4h0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,ie,h.q.hL,g,t,xx,y,s1h0,s4h0]
       ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,lev,high.eq,la,h.q.hL,g,t,xx,y,s0h0,s1h0,s2h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,lev,hg,high.eq,high.w5,h.q.hL,t,xx,y,s1h0]
   ·rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
    ·rcases step53 k (26) with s1h0|s1h0
     ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,av,lev,ie,high.eq,high.w2,high.w5,lm,h.q.hX,g,t,ll,y,s0h1,s1h0]
     ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,um,av,lev,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h1,s3h0]
       ·rcases h.uCases with s4h0|⟨s4h0,s4h1,s4h2,s4h3,s4h4⟩
        ·rcases splitGap53 h.modT (by decide) (2) with s5h0|s5h0
         ·linarith only[h.q.hc,h.q.he.1,h.pay.pos,lev,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s2h0,s4h0,s5h0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,lev,high.eq,lm,h.q.hX,g,t,ll,y,s1h0,s2h0,s3h0,s4h0,s5h0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with s5h0|s5h0
         ·linarith only[h.q.hc,h.q.hv.2,h.pay.pos,av,lev,hg,high.eq,high.w5,h.q.hX,t,ll,y,s0h1,s1h0,s2h0,s4h0,s5h0]
         ·linarith only[h.q.hc,h.q.he.1,h.pay.pos,h.pay.floor,um,lev,high.eq,lm,h.q.hX,g,t,ll,y,s0h1,s1h0,s2h0,s5h0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.pay.pos,lev,high.eq,h.q.hX,g,ll,y,s0h0,s1h0,s2h0,s2h1,s2h4,s2h5]
    ·rcases splitGap53 h.q.hp (by decide) (10) with s1h0|s1h0
     ·rcases step53 p (53) with s2h0|s2h0
      ·linarith only[h.q.hc,h.q.hv.2,ut,lev,ie,high.eq,high.w2,lm,h.q.hX,g,t,ll,y,s0h0,s0h3,s1h0,s2h0]
      ·linarith only[h.q.hc,h.q.ha,ut,lev,hg,high.eq,high.w2,lm,h.q.hX,t,ll,y,s0h0,s0h2,s1h0,s2h0]
     ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
      ·rcases step53 p (79) with s3h0|s3h0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,lev,high.eq,h.q.hX,g,t,ll,y,s0h0,s0h1,s0h3,s1h0,s2h0,s3h0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,ut,lev,high.eq,h.q.hX,g,t,ll,y,s0h0,s0h1,s1h0,s2h0,s3h0]
      ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,lev,ie,high.eq,high.w2,h.q.hX,g,t,ll,y,s0h1,s0h3,s2h0,s2h1,s2h5]
    ·rcases h.vCases with s1h0|⟨s1h0,s1h1,s1h2,s1h3,s1h4,s1h5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,ut,lev,high.eq,high.w5,lm,h.q.hX,g,t,ll,y,s0h0,s0h1,s0h3,s1h0]
     ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,lev,ie,high.eq,high.w2,high.w5,h.q.hX,g,t,ll,y,s0h3,s1h0,s1h1,s1h5]
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,ut,lev,ie,high.eq,lm,h.q.hX,g,t,ll,y,s0h0,s0h2,s0h3,s0h4]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pole.1,ut,uv,lev,ie,high.eq,high.w5,h.q.hX,g,t,ll,y,s0h3,s0h4]
   ·rcases seven g t with ⟨t7,y7⟩|t8
    ·change -8*H≤yT at y7
     rcases h.mains60 high with ⟨s0h0,s0h1⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.pos,h.pay.floor,uv,av,lev,high.w2,high.w5,h.q.hL,h.q.hX,g,t,y7,s0h1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.eq,h.q.hL,h.q.hX,g,t,y7,s0h1,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,ut,lev,high.w2,high.w5,lm,h.q.hL,h.q.hX,g,t,y7,s0h0,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,high.w5,lm,h.q.hL,h.q.hX,g,t,y7,s0h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.pay.pole.1,un,uv,lev,high.eq,high.w5,h.q.hL,h.q.hX,g,t,y7,s0h3,s0h4]
    ·rcases step53 k (42) with s0h0|s0h0
     ·rcases h.mains60 high with ⟨s1h0,s1h1⟩|⟨s1h0,s1h1,s1h2,s1h3⟩|⟨s1h0,s1h1,s1h2,s1h3⟩|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩|⟨s1h0,s1h1,s1h2,s1h3,s1h4⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,un,uv,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s1h0,s1h1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.pay.pos,ut,lev,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s1h0,s1h3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,ut,lev,high.eq,lm,la,h.q.hL,h.q.hX,g,y,t8,s1h0,s1h3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s1h3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pos,h.pay.pole.1,un,uv,lev,ie,high.eq,lm,h.q.hL,h.q.hX,g,y,t8,s1h3]
     ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (8) with s1h0|s1h0
      ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.floor,ut,av,lev,high.eq,high.w2,h.q.hL,h.q.hX,g,y,s0h0,s1h0,s2h0]
       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,lev,ie,high.eq,high.w2,high.w5,h.q.hL,h.q.hX,g,y,t8,s2h0,s2h1,s2h5]
      ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.pay.pole.1,h.pay.floor,un,uv,lev,high.eq,high.w2,lm,h.q.hL,h.q.hX,g,y,s0h0,s1h0]
  ·have y:=many g
   simp only[Mode53.spec,gSpec45] at y
   rcases many32 (h.bucket hg) h.q.hH g two three with ⟨s0h0,s0h1,s0h2⟩|⟨s0h0,s0h1,s0h2,s0h3⟩|⟨s0h0,s0h1,s0h2⟩|⟨s0h0,s0h1,s0h2⟩|⟨s0h0,s0h1,s0h2,s0h3,s0h4⟩|⟨s0h0,s0h1,s0h2⟩|⟨s0h0,s0h1⟩
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,lev,high.eq,high.w5,h.q.hL,h.q.hX,g,y,s0h1,s0h2]
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pos,ut,av,high.eq,high.w2,la,h.q.hX,g,y,s0h1,s0h2,s0h3]
   ·rcases splitGap53 h.q.hp (by decide) (21) with s1h0|s1h0
    ·linarith only[h.q.hi,h.pay.pos,h.pay.pole.1,un,av,lev,ie,high.eq,high.w2,high.w5,h.q.hL,h.q.hX,g,y,s0h1,s0h2,s1h0]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,lev,ie,high.eq,high.w5,h.q.hL,h.q.hX,y,s0h0,s0h1,s0h2,s1h0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,av,cm,lev,high.eq,lm,h.q.hL,h.q.hX,y,s0h0,s0h2]
   ·linarith only[h.q.hi,h.pay.pos,h.pay.pole.1,un,av,cm,ie,high.eq,high.w2,lm,y,s0h0,s0h2,s0h3,s0h4]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,lev,high.eq,lm,h.q.hL,h.q.hX,y,s0h0,s0h2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,uv,cm,lev,high.eq,high.w2,high.w5,la,h.q.hL,h.q.hX,y,s0h0,s0h1]
