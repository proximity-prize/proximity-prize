import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteG32x0x60:Rules53 .g 32 ⟨245977845,109817879,-415363707,93948152,113733752,-70781547,-55979498,0,2561144,0,0,5000000000,-61012905,20,6278476,0,3988781⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hv.2
  have F:=h.oddLimit
  have I:=h.q.hr
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.bi
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,M,I,B,h.so,A,un,J,N,ezr,erz,kz,l,y]
  ·linarith only[lev,M,D,I,B,A,un,yn,J,N,K,ezr,erz,t,y,F]
  ·linarith only[lev,M,D,I,B,A,yn,J,N,K,ezr,erz,kz,t,y,F]
  ·linarith only[lev,M,D,I,B,A,yn,J,N,K,ezr,erz,kz,t,y,F]
  ·linarith only[lev,M,D,I,h.so,A,J,N,K,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.hL
  have F:=h.q.he.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have M:=h.q.hi
  have N:=h.q.ha
  have Q:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,I,B,h.q.hK,F,J,A,un,uv,Q,K,D,hg,her,y,s0]
   ·linarith only[lev,I,B,h.q.hK,N,F,J,A,un,uv,ue,Q,K,D,hg,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,M,I,B,J,A,uv,ue,yn,cm,K,D,her,t,y,h.oddLimit,s0]
    ·rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 h.q.hp (by decide) (16) with s3|s3
       ·linarith only[lev,I,B,N,F,J,A,av,Q,K,D,hg,t,y,s0,s2,s3]
       ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
        ·rcases step53 i 0 with s5|s5
         ·linarith only[lev,I,N,F,J,A,av,Q,K,D,hg,t,y,s0,s1,s2,s5]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
          ·rcases step53 a (0) with s7|s7
           ·rcases step53 w (29) with s8|s8
            ·linarith only[lev,I,N,J,A,av,Q,K,D,ie,t,y,s0,s2,s3,s5,s8]
            ·linarith only[lev,I,B,F,J,A,av,cm,K,D,t,y,s0,s2,s3,s4,s8]
           ·linarith only[lev,I,B,F,J,A,ut,Q,K,D,hg,t,y,s0,s2,s3,s7]
          ·linarith only[lev,I,B,F,J,A,ut,av,ya,cm,K,D,t,y,s0,s2,s3,s6]
        ·linarith only[lev,I,B,N,J,A,uv,K,D,ef,gr,her,y,s0,s2,s3,s4,s41]
        ·linarith only[lev,I,B,N,J,A,uv,K,D,ef,gr,her,y,s0,s2,s3,s4,s41]
        ·linarith only[lev,I,B,N,J,A,uv,K,D,ef,gr,her,y,s0,s2,s3,s4,s41]
      ·have s26:1≤e:=by have:=M;omega
       linarith only[lev,I,B,F,J,A,uv,Q,K,D,hg,t,y,s0,s1,s21,s23]
     ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,I,B,N,J,A,uv,cm,K,D,her,t,y,s0,s1,s2,s3]
       ·have s36:1≤e:=by have:=M;omega
        rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases step53 w (28) with s5|s5
         ·linarith only[lev,M,I,B,J,A,uv,cm,K,D,ie,t,y,s0,s1,s31,s5]
         ·linarith only[lev,I,B,F,J,A,uv,cm,K,D,t,y,s1,s2,s33,s5]
        ·linarith only[lev,M,I,B,F,J,A,uv,ya,Q,K,D,t,y,s0,s1,s31,s4]
      ·linarith only[lev,M,I,B,N,F,J,A,uv,K,D,her,t,y,s0,s1,s2,s21]
      ·linarith only[lev,M,I,B,N,J,A,uv,K,D,ef,her,t,y,s0,s1,s2,s21]
      ·linarith only[lev,M,I,B,N,J,A,uv,K,D,ef,her,t,y,s0,s1,s2,s21]
   ·linarith only[lev,M,I,F,J,A,un,uv,cm,K,D,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,M,I,F,J,A,un,uv,cm,K,D,ef,gr,her,y2,l]
   ·linarith only[lev,M,I,F,J,A,un,uv,ue,cm,K,D,gr,her,z3,y]
  ·linarith only[lev,I,B,F,J,A,un,uv,ue,cm,K,D,ef,gr,her,y]
  ·linarith only[lev,M,I,B,F,J,A,uv,cm,K,D,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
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
    ·linarith only[lev,I,B,Q,D,re,J,A,uv,F,K,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,I,B,D,J,A,un,uv,F,K,hg,hs,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,B,Q,D,re,J,A,uv,F,K,hs,rv,lmu,t,l,y,s0]
    ·linarith only[lev,I,B,D,re,J,A,uv,F,K,hg,hs,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,B,Q,D,re,J,A,uv,cm,K,hs,rv,lmu,l,y,g,s0]
    ·linarith only[lev,I,B,D,re,J,A,uv,F,K,hg,hs,rv,lmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,B,re,J,A,ut,ue,cm,K,hs,rv,l,y,g,s0]
    ·have s06:1≤e:=by have:=N;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,N,I,D,J,A,ut,cm,K,hs,rv,l,y,g,s07,s1]
     ·linarith only[lev,N,I,B,D,J,A,uv,cm,K,hs,rv,l,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,B,Q,D,J,A,uv,F,K,h.q.hL,hg,hs,rv,y,h.limit,s0]
   ·linarith only[lev,I,B,D,re,J,A,uv,F,K,hs,rv,hL,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  have K:=h.q.hi
  have M:=h.q.hc
  have N:=h.vCases
  have Q:=h.so
  have R:=h.q.hp
  have S:=h.b0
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
   ·linarith only[lev,J,B,D,Q,A,uv,M,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,S,B,D,Q,A,uv,M,I,F,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,S,B,D,Q,A,uv,M,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·rcases splitGap53 R (by decide) (14) with s0|s0
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,S,B,D,Q,A,ut,uv,M,I,F,hg,high.eq,la,y,t,s1]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,S,B,D,A,uv,M,I,F,hg,high.eq,la,y,t,s0,s11,s13]
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,J,Q,A,uv,M,I,F,hg,ie,high.eq,high.w2,la,y,t,s0,s1]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,K,J,B,Q,A,uv,cm,I,F,ie,high.eq,g,y,t,s0,s11]
   ·linarith only[lev,J,B,D,Q,A,un,uv,M,I,hg,high.eq,high.w2,la,y,t,l]
   ·rcases splitGap53 R (by decide) (11) with s0|s0
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 R (by decide) (10) with s2|s2
      ·linarith only[lev,S,B,D,A,ut,av,M,I,F,hg,high.eq,la,y,t,s1,s2]
      ·linarith only[lev,J,Q,A,ut,M,I,F,hg,ie,high.eq,high.w2,la,y,t,s1,s2]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,S,B,D,A,uv,M,I,F,hg,high.eq,la,y,t,s0,s11,s13]
    ·linarith only[lev,K,J,B,Q,A,uv,cm,I,F,ie,high.eq,la,g,y,t,s0]
   ·rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,J,B,D,A,ut,cm,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=K;omega
     linarith only[lev,J,B,D,A,ut,cm,I,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,J,B,D,A,ut,uv,cm,I,F,high.w2,high.w5,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=K;omega
      linarith only[lev,J,B,D,A,ut,uv,cm,I,F,high.eq,high.w2,high.w5,g,y7,eq7,s01]
    ·linarith only[lev,J,B,D,Q,A,un,uv,cm,I,F,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,K,J,B,D,Q,A,uv,I,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,K,J,B,D,Q,A,uv,I,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (20) with s2|s2
     ·linarith only[lev,J,B,h.q.ha,D,A,ut,I,F,high.w2,high.w5,lm,la,cg,y,s0,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,J,A,ut,I,F,ie,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s4]
       ·rcases step53 i 0 with s5|s5
        ·linarith only[lev,J,h.q.ha,A,av,I,F,high.eq,high.w2,lm,g,cg,y,s0,s1,s2,s5]
        ·linarith only[lev,J,A,ut,ay,I,F,high.eq,lm,g,cg,y,s0,s1,s2,s3,s4,s5]
      ·rcases splitGap53 R (by decide) (21) with s4|s4
       ·linarith only[lev,J,B,D,A,ut,ya,I,F,high.w5,lm,g,cg,y,s0,s1,s3,s4]
       ·linarith only[lev,J,Q,A,ut,I,F,ie,high.w2,high.w5,g,cg,y,s0,s1,s4]
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 R (by decide) (21) with s2|s2
     ·linarith only[lev,J,B,D,A,ut,I,F,high.w2,g,cg,y,s0,s1,s13,s2]
     ·linarith only[lev,K,J,D,A,ut,I,F,high.eq,high.w2,la,g,cg,y,s0,s11,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,K,J,B,D,Q,A,uv,I,F,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,J,B,D,A,ut,uv,I,high.eq,high.w2,lm,la,g,cg,y,s02,s1]
    ·have s16:1≤e:=by have:=K;omega
     linarith only[lev,K,J,D,A,ut,cm,I,high.eq,high.w2,g,y,s0,s02,s1,s11,s13]
   ·linarith only[lev,J,B,D,Q,A,ut,uv,cm,I,F,high.eq,high.w2,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,J,B,D,Q,A,ut,uv,I,F,high.eq,high.w2,lm,la,g,cg,y]
theorem siteG32x1x60:Rules53 .g 32 ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩:=by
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
  ·linarith only[lev,h.q.hi,K,h.so,A,yn,D,M,ezr,erz,kz,kwz,l,x,y,B]
  ·linarith only[lev,K,h.q.hv.1,h.q.hr,F,A,ur,yn,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hr,F,h.so,A,ur,yn,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hr,F,h.so,A,ur,yn,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.he.2,h.so,A,ue,D,M,I,J,ez,erz,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.hc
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
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,N,I,h.q.hK,D,R,A,uk,M,Q,J,K,hg,her,y,B,s0,s1,s2]
     ·have s26:1≤e:=by have:=F;omega
      linarith only[lev,F,N,I,h.q.hK,D,R,A,uv,ya,cm,Q,J,K,her,y,B,s0,s21]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,N,I,h.q.hK,D,R,A,uk,M,Q,J,K,hg,her,y,B,s0,s2]
     ·have s26:1≤e:=by have:=F;omega
      linarith only[lev,F,N,I,D,R,A,uv,ya,cm,Q,J,K,her,y,B,s0,s1,s21]
   ·linarith only[lev,F,N,D,R,A,un,uv,ue,ya,cm,Q,J,K,ef,her,y,B,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,N,I,D,R,A,uv,M,Q,J,hg,her,t,y,x,B,s0]
    ·linarith only[lev,F,N,I,R,A,uv,ya,M,cm,Q,J,ef,her,t,y,x,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,F,N,I,D,R,A,uv,M,Q,J,K,her,t,y,x,B,s0]
    ·linarith only[lev,F,N,I,R,A,uv,ya,M,cm,Q,J,K,ef,her,t,y,B,s0]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0
    ·linarith only[lev,F,N,I,D,R,A,uv,M,Q,K,hg,ef,z2,y2,l,B,s0]
    ·linarith only[lev,F,N,I,h.q.ha,R,A,uv,ya,cm,Q,K,ef,her,z2,y2,l,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,F,N,D,R,A,un,uv,M,Q,J,K,hg,her,z3,y,B,s0]
    ·linarith only[lev,F,N,I,D,R,A,uv,ya,M,cm,Q,J,K,ef,her,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,N,D,A,un,uv,M,Q,J,K,hg,ef,her,j,y,B,s0]
   ·linarith only[lev,F,N,I,A,uv,ya,M,cm,Q,J,K,ie,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,N,D,A,un,uv,M,cm,Q,J,K,hw,ef,t,y,B,s0]
   ·linarith only[lev,F,N,D,A,un,uv,ya,M,Q,J,K,hg,hw,ef,her,y,B,s0]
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
     ·linarith only[lev,I,D,re,J,A,un,ue,cm,K,hs,l,x,y,g,B,s0,s1]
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
   ·linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,h.q.hL,hg,hs,rv,hL,hX,y,B,s0]
   ·linarith only[lev,F,I,D,J,A,un,uv,cm,K,hs,rv,hL,hX,lmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
  have S:=h.b0
  have U:=h.q.hv.1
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
   ·linarith only[lev,D,B,N,A,ue,ya,M,J,hg,high.eq,high.w2,lm,la,y,t,l,x,h.oddLimit]
   ·linarith only[lev,D,S,B,N,A,uv,ya,M,J,F,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,D,S,B,N,A,uv,ya,M,J,I,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,S,B,N,A,uv,ya,M,J,F,I,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,K,B,N,A,uv,ya,M,J,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·rcases splitGap53 R (by decide) (11) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 R (by decide) (10) with s2|s2
      ·linarith only[lev,D,S,U,B,N,A,ut,ya,M,J,F,hg,high.eq,la,y,t,x,s2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only[lev,D,S,U,N,A,ut,ya,M,J,F,hg,high.eq,la,y,t,x,s2,s3]
       ·linarith only[lev,D,S,U,B,N,A,ut,ya,M,J,F,hg,high.eq,y,t,x,s2,s3]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,S,B,A,ut,ya,M,J,F,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·linarith only[lev,D,K,B,N,A,uv,ya,M,J,F,hg,high.eq,high.w2,lm,y,t,x,s0]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (10) with s1|s1
     ·linarith only[lev,K,h.q.ha,B,A,av,ya,M,cm,J,I,high.eq,high.w2,high.w5,lm,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·linarith only[lev,D,K,A,ut,ya,cm,J,I,high.eq,high.w5,lm,g,y,t,l,s0,s1,s2]
      ·linarith only[lev,D,K,B,A,ut,ya,cm,J,I,high.w2,high.w5,lm,g,y,t,l,s0,s1,s2]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,cm,J,I,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,D,K,h.q.ha,B,A,av,ya,cm,J,F,I,high.eq,high.w5,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,K,B,A,ut,ya,cm,J,F,I,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,K,B,A,un,uv,ya,cm,J,F,I,high.eq,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,K,B,N,A,uv,ya,J,F,I,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,K,B,N,A,ut,ya,J,I,high.w2,high.w5,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (20) with s2|s2
     ·linarith only[lev,D,K,h.q.ha,B,A,av,ya,J,F,I,high.w2,high.w5,lm,la,cg,y,s0,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,D,K,A,ut,ya,J,F,I,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s3,s4]
       ·linarith only[lev,D,K,A,ut,ya,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s3,s4]
      ·rcases splitGap53 R (by decide) (21) with s4|s4
       ·linarith only[lev,D,K,B,A,ut,ya,J,F,I,high.w5,lm,g,cg,y,s0,s1,s3,s4]
       ·linarith only[lev,D,K,A,ut,ya,J,F,I,ie,high.eq,high.w5,lm,g,cg,y,s0,s1,s4]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,J,F,I,high.eq,high.w2,g,cg,y,s0,s1,s11,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,K,B,N,A,uv,ya,J,F,I,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,K,B,N,A,ut,ya,cm,J,high.eq,lm,la,g,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,J,high.eq,high.w2,lm,la,g,cg,y,s02,s03,s11,s13]
   ·linarith only[lev,D,K,h.q.hv.2,B,N,A,uv,ya,cm,J,F,I,high.eq,high.w2,high.w5,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,K,B,N,A,uv,ya,cm,J,F,I,high.w2,high.w5,lm,la,cg,y,h.oddLimit]
theorem siteG32x2x60:Rules53 .g 32 ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩:=by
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
  ·linarith only[lev,B,J,A,un,ue,yn,D,K,F,I,ezr,erz,kwz,t,y,h.oddLimit]
  ·linarith only[lev,B,J,A,un,ue,D,K,F,I,ez,ezr,erz,kwz,t,y]
  ·linarith only[lev,B,J,A,un,ue,D,K,F,I,ez,ezr,erz,kwz,t,y]
  ·linarith only[lev,B,J,h.q.he.2,A,uv,D,K,F,I,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.cz
  have J:=h.bi
  have K:=h.so
  have M:=h.q.hv.2
  have N:=h.q.ha
  have Q:=h.q.hX
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·linarith only[lev,J,M,h.q.hK,B,K,A,un,uv,R,I,D,Q,hg,y,s0,s1]
    ·linarith only[lev,F,J,M,B,K,A,uv,R,I,D,Q,hg,her,y,s0,s1]
   ·linarith only[lev,F,J,h.q.hK,N,B,K,A,un,uv,ue,R,I,D,Q,hg,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,J,M,B,re,K,A,uv,cm,I,D,ef,her,y,x,s0]
    ·rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 h.q.hp (by decide) (16) with s3|s3
       ·linarith only[lev,F,J,N,B,K,A,av,R,I,D,hg,t,y,x,s0,s2,s3]
       ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
        ·rcases step53 i 0 with s5|s5
         ·linarith only[lev,h.b0,h.q.hv.1,N,B,K,A,ut,R,I,D,hg,t,y,x,s0,s1,s5]
         ·linarith only[lev,J,N,B,K,A,av,cm,I,D,her,t,y,x,s0,s2,s3,s5]
        ·linarith only[lev,F,J,N,B,K,A,uv,I,D,ef,her,y,x,s0,s2,s3,s4,s41]
        ·linarith only[lev,F,J,N,B,A,uv,I,D,ef,her,t,y,x,s0,s2,s3,s4,s41]
        ·linarith only[lev,F,J,N,B,A,uv,I,D,ef,her,t,y,x,s0,s2,s3,s4,s41]
      ·have s26:1≤e:=by have:=F;omega
       linarith only[lev,F,J,B,K,A,un,uv,R,I,D,hg,t,y,x,s0,s1,s21]
     ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only[lev,F,J,N,B,K,A,uv,av,cm,I,D,t,y,x,s0,s1,s3]
       ·have s36:1≤e:=by have:=F;omega
        rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases step53 w (28) with s5|s5
         ·linarith only[lev,F,J,B,K,A,un,uv,cm,I,D,t,y,x,s0,s1,s31,s5]
         ·linarith only[lev,J,B,K,A,ut,uv,cm,I,D,t,y,x,s1,s2,s33,s5]
        ·linarith only[lev,F,J,M,B,K,A,uv,ya,R,I,D,t,y,x,s0,s1,s31,s4]
      ·linarith only[lev,F,J,N,B,K,A,un,uv,I,D,her,t,y,x,s0,s1,s2,s21]
      ·linarith only[lev,F,J,M,N,B,K,A,uv,I,D,ef,her,y,x,s0,s1,s2,s21]
      ·linarith only[lev,F,J,M,N,B,K,A,uv,I,D,ef,her,y,x,s0,s1,s2,s21]
   ·linarith only[lev,F,J,B,K,A,un,uv,cm,I,D,Q,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0
    ·linarith only[lev,F,J,M,B,re,K,A,uv,cm,I,D,Q,ef,her,y2,s0]
    ·linarith only[lev,F,J,M,N,B,K,A,uv,cm,I,D,Q,ef,her,y2,l,s0]
   ·linarith only[lev,F,J,B,K,A,un,uv,ue,cm,I,D,Q,gr,her,z3,y]
  ·linarith only[lev,F,J,B,K,A,un,uv,ue,cm,I,D,Q,ef,gr,her,y]
  ·linarith only[lev,F,J,M,B,K,A,uv,cm,I,D,Q,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hv.2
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
    ·linarith only[lev,D,F,K,Q,B,I,A,uv,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,D,F,B,I,A,un,uv,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,N,J,hg,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,D,F,K,B,I,A,uv,N,J,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,cm,J,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only[lev,D,F,K,B,I,A,uv,N,J,hg,hs,rv,lmu,xmu,t,y,s0]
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
       ·linarith only[lev,D,F,K,B,I,A,uv,cm,J,hk,l,x,y,g,s1,s3]
       ·linarith only[lev,F,K,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s1,s3]
      ·linarith only[lev,D,F,K,B,I,A,uv,ya,cm,J,hs,l,x,y,g,s01,s1,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,F,Q,B,I,A,un,uv,N,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,D,F,B,I,A,uv,ue,cm,J,hs,rv,lmu,xmu,g,y,s0,s1]
    ·linarith only[lev,D,F,B,I,A,uv,ue,N,J,hs,rv,hL,hX,g,y,s0,s1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.bi
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.b0
  have U:=h.q.hp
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
   ·linarith only[lev,D,S,B,N,A,uv,Q,J,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,S,K,B,N,A,uv,Q,J,F,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,S,K,B,N,A,uv,Q,J,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·rcases splitGap53 U (by decide) (14) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,S,B,N,A,ut,Q,J,F,I,hg,high.eq,la,y,t,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,S,K,B,A,uv,Q,J,F,I,hg,high.eq,la,y,t,s0,s11,s13]
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,M,B,N,A,uv,Q,J,F,I,high.eq,lm,la,y,t,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,M,K,B,A,uv,cm,J,F,I,high.eq,la,g,y,t,s0,s11]
   ·linarith only[lev,D,S,B,N,A,un,uv,Q,J,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 U (by decide) (11) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,S,B,N,A,ut,Q,J,F,hg,high.eq,lm,la,y,t,x,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,S,K,B,A,uv,Q,J,F,hg,high.eq,la,y,t,x,s0,s11,s13]
    ·linarith only[lev,D,M,K,B,N,A,uv,cm,J,F,high.eq,la,g,y,t,x,s0]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,M,h.q.ha,B,A,av,cm,J,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,M,B,A,ut,cm,J,I,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,M,h.q.ha,B,A,av,cm,J,F,I,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,M,B,A,ut,cm,J,F,I,high.eq,high.w2,high.w5,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,M,B,N,A,un,uv,cm,J,F,I,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,S,K,B,N,A,uv,J,F,I,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,S,K,B,N,A,uv,J,I,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 U (by decide) (20) with s2|s2
     ·linarith only[lev,M,h.q.ha,B,A,ut,av,J,F,I,high.w2,high.w5,lm,la,cg,y,s0,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,D,M,N,A,ut,J,F,I,high.w2,high.w5,g,cg,y,s0,s1,s4]
       ·rcases step53 i 0 with s5|s5
        ·rcases step53 a (0) with s6|s6
         ·linarith only[lev,D,M,A,ut,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s4,s6]
         ·rcases splitGap53 U (by decide) (21) with s7|s7
          ·linarith only[lev,M,B,A,ut,J,F,I,high.w5,lm,g,cg,y,s0,s1,s5,s6,s7]
          ·linarith only[lev,D,M,B,N,A,ut,J,F,I,high.w5,g,cg,y,s0,s1,s7]
        ·linarith only[lev,M,B,A,ut,ay,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s3,s5]
      ·linarith only[lev,D,M,B,A,ut,ya,J,F,I,high.eq,high.w5,lm,g,cg,y,s0,s1,s3]
    ·have s16:1≤e:=by have:=D;omega
     rcases splitGap53 U (by decide) (21) with s2|s2
     ·linarith only[lev,D,M,B,A,ut,J,F,I,high.w2,g,cg,y,s0,s1,s13,s2]
     ·linarith only[lev,D,M,K,B,A,uv,J,F,I,high.eq,high.w2,g,cg,y,s0,s11,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,M,K,B,N,A,uv,J,F,I,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,M,B,N,A,uv,J,high.eq,hw,high.w2,lm,la,g,cg,y,s02,s03]
   ·linarith only[lev,D,M,B,N,A,ut,uv,cm,J,F,I,high.eq,high.w2,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,M,B,N,A,uv,J,F,I,high.eq,hw,high.w2,lm,la,g,cg,y]
