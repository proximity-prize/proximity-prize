import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
section
theorem siteF64x0x60:Rules53 .f 64 ⟨380730093,109819379,-415363107,91827719,115854784,-147998317,-38161470,0,34896208,0,0,5000002400,-78643705,320,5118518,0,1947018⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.bi,re,h.so,A,un,h.q.hc,h.cz,ezr,erz,kz,t,l,y]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.so,A,ut,uv,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hv.2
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
   ·linarith only[lev,I,F,h.q.ha,B,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
   ·linarith only[lev,I,F,B,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,h.q.hi,I,B,J,A,un,uv,ue,cm,K,D,gr,her,t,y]
   ·linarith only[lev,h.q.hi,I,B,re,J,A,un,uv,cm,K,D,gr,her,a1,y]
   ·linarith only[lev,h.q.hi,I,F,B,J,A,uv,ue,cm,K,D,gr,her,a1,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hi
  have N:=h.q.hc
  have Q:=h.vCases
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,R,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,R,B,re,I,A,uv,N,J,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,R,B,re,I,A,uv,N,J,hg,hs,rv,lmu,t,y,s0]
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 w (21) with s2|s2
      ·linarith only[lev,F,D,B,I,A,ut,N,J,hg,hk,lmu,t,y,s0,s1,s2]
      ·linarith only[lev,F,D,B,h.q.hs,I,A,ut,uk,N,J,hk,lmu,t,y,s0,s2]
     ·have s16:1≤e:=by have:=K;omega
      have s17:=hv s1
      rcases splitGap53 h.q.hp (by decide) (15) with s2|s2
      ·linarith only[lev,F,D,B,I,A,ut,N,J,hg,hk,lmu,t,y,s0,s13,s2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases step53 w (20) with s4|s4
        ·linarith only[lev,K,F,D,B,I,A,uv,cm,J,hk,l,y,g,s2,s4]
        ·linarith only[lev,F,D,B,I,A,uv,cm,J,hs,lmu,l,y,g,s0,s2,s4]
       ·linarith only[lev,K,F,B,I,A,un,uv,ya,cm,J,hk,l,y,g,s11,s2,s3]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,F,B,re,I,A,ut,ue,cm,J,hk,l,y,g,s0,s1]
     ·linarith only[lev,F,B,re,I,A,ut,cm,J,hk,hs,l,y,g,s0,s1]
    ·have s06:1≤e:=by have:=K;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,K,F,B,I,A,ut,cm,J,hk,rv,l,y,g,s07,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·linarith only[lev,K,F,B,I,A,un,uv,cm,J,hk,l,y,g,s1,s3]
       ·linarith only[lev,F,D,B,I,A,uv,cm,J,hs,rv,l,y,g,s1,s3]
      ·linarith only[lev,K,F,D,B,I,A,uv,ya,cm,J,hk,l,y,g,s01,s1,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,D,R,B,I,A,uv,ue,N,J,hs,rv,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,g,y,s1,s11,s2]
     ·linarith only[lev,F,D,B,I,A,uv,ue,J,hk,rv,hL,g,y,s1,s11,s21]
     ·rcases Q with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·linarith only[lev,F,D,B,re,I,A,ut,ue,J,hk,y,s1,s11,s2,s21,s3]
      ·have s36:1≤e:=by have:=K;omega
       have s37:=hv s3
       rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
       ·linarith only[lev,K,F,B,I,A,ut,J,hk,rv,y,s1,s11,s2,s21,s37,s4]
       ·linarith only[lev,K,F,D,B,I,A,uv,J,hk,rv,y,s1,s11,s2,s21,s4]
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,hL,y,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.bi
  have I:=h.cz
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.so
  have N:=h.q.hi
  have Q:=h.q.hp
  have R:=h.vCases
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
   ·linarith only[lev,F,B,D,M,A,uv,J,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,F,B,D,M,A,uv,J,I,K,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,F,B,D,M,A,uv,J,I,hg,high.eq,hw,high.w2,la,y,l,h.limit]
   ·linarith only[lev,N,F,B,h.q.ha,D,A,uv,J,I,K,hg,high.eq,hw,la,y,t]
   ·linarith only[lev,F,B,D,M,A,uv,J,I,hg,high.eq,high.w2,lm,la,y,l,h.limit]
   ·rcases splitGap53 Q (by decide) (22) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 Q (by decide) (21) with s2|s2
      ·linarith only[lev,F,B,D,A,ut,av,J,I,K,hg,high.eq,la,y,t,s1,s2]
      ·linarith only[lev,F,B,D,M,A,ut,uv,J,I,K,high.eq,la,y,t,s1,s2]
     ·have s16:1≤e:=by have:=N;omega
      linarith only[lev,F,B,D,A,ut,av,J,I,K,hg,high.eq,la,y,t,s0,s11]
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,F,B,D,M,A,uv,J,I,K,high.eq,lm,la,y,t,s0,s1]
     ·have s16:1≤e:=by have:=N;omega
      linarith only[lev,N,F,B,M,A,uv,cm,I,K,ie,high.eq,g,y,t,s0,s11]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 Q (by decide) (20) with s1|s1
     ·linarith only[lev,F,B,h.q.ha,D,A,ut,cm,I,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·linarith only[lev,F,B,A,ut,cm,I,high.w2,high.w5,la,g,y,t,l,s0,s4,s5]
         ·linarith only[lev,N,F,A,ut,cm,I,high.eq,lm,g,y,t,l,s0,s1,s4,s5]
        ·linarith only[lev,F,D,A,ut,cm,I,high.eq,high.w5,lm,g,y,t,l,s0,s3,s4]
       ·linarith only[lev,F,A,ut,ay,cm,I,ie,high.eq,lm,g,y,t,l,s0,s1,s2,s3]
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·linarith only[lev,F,B,D,A,ut,ya,cm,I,high.eq,high.w5,lm,y,t,l,s0,s2,s3]
       ·linarith only[lev,F,B,D,A,ut,cm,I,high.w2,high.w5,g,y,t,l,s0,s3]
    ·have s06:1≤e:=by have:=N;omega
     rcases splitGap53 Q (by decide) (21) with s1|s1
     ·linarith only[lev,F,B,D,A,ut,cm,I,high.eq,high.w2,g,y,t,l,s0,s01,s1]
     ·linarith only[lev,N,F,D,A,un,uv,cm,I,high.eq,high.w2,g,y,t,l,s01,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,F,B,D,M,A,uv,cm,I,K,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,F,B,D,M,A,uv,cm,I,K,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,F,B,D,M,A,uv,J,I,K,hg,high.eq,high.w2,lm,la,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,F,B,D,M,A,uv,J,I,K,hg,high.eq,high.w2,lm,la,g,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,F,B,D,M,A,uv,J,I,K,hg,high.eq,high.w2,lm,la,cg,y]
theorem siteF64x1x60:Rules53 .f 64 ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.bi,h.so,A,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y,B]
  ·linarith only[lev,h.q.hi,h.bi,h.so,A,ur,ue,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,B]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.q.he.2,h.so,A,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,kwz,low,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,D,I,h.q.ha,M,A,un,uv,ue,ya,h.q.hc,cm,J,F,her,y,x,B]
   ·linarith only[lev,D,I,h.q.he.2,M,A,un,uv,ue,cm,J,F,gr,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·linarith only[lev,D,I,M,A,un,uv,ue,cm,J,F,ef,her,a1,y,B,s0]
    ·linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,F,ef,her,a1,y,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,D,I,M,A,un,uv,ue,cm,J,F,ef,her,a1,y,B,s0]
    ·linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,ef,her,a1,l,y,B,s0]
   ·linarith only[lev,D,I,K,h.q.he.2,A,uv,cm,J,F,hw,ef,gr,her,a1,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have N:=h.q.hc
  have Q:=h.vCases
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
   ·rcases nu with s0|s0
    ·linarith only[lev,F,K,R,D,I,A,un,ue,ya,N,J,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,K,D,I,A,uv,ue,N,J,hg,hs,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,K,R,D,I,A,un,ue,ya,N,J,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,K,D,I,A,uv,ue,N,J,hg,hs,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,K,R,D,I,A,un,ue,ya,N,J,hg,hs,rv,lmu,t,y,s0]
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 w (21) with s2|s2
      ·linarith only[lev,F,K,D,I,A,ut,N,J,hg,hk,lmu,t,y,B,s0,s1,s2]
      ·linarith only[lev,h.q.hv.1,D,I,A,ut,ya,N,cm,J,hk,hs,lmu,t,y,h.limit,B,s0,s2]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lev,F,K,D,I,A,uv,ya,N,J,hg,hs,rv,lmu,t,y,B,s0,s11]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,K,re,I,A,ue,cm,J,hs,rv,hL,l,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,K,D,I,A,ue,ya,cm,J,hs,rv,l,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,K,R,D,I,A,un,ue,ya,N,J,hs,rv,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,K,D,I,A,un,uv,cm,J,hs,rv,lmu,g,y,B,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,K,D,I,A,uv,ue,cm,J,hs,rv,g,y,B,s0,s1,s2]
     ·linarith only[lev,F,K,D,I,A,uv,ue,J,hs,rv,hL,g,y,B,s0,s1,s21]
     ·rcases Q with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·linarith only[lev,K,D,re,I,A,un,ue,J,hs,y,B,s0,s1,s11,s2,s21,s3]
      ·have s36:1≤e:=by have:=F;omega
       have s37:=hv s3
       linarith only[lev,F,K,D,I,A,ue,ya,J,hs,rv,y,B,s1,s11,s2,s21,s31,s37]
     ·linarith only[lev,F,K,D,I,A,uv,ue,cm,J,hs,rv,hL,y,B,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.q.hc
  have K:=h.so
  have M:=h.oddLimit
  have N:=h.bi
  have Q:=h.q.hp
  have R:=h.b0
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
   ·linarith only[lev,D,R,B,K,A,uv,ya,J,F,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,R,B,K,A,uv,ue,ya,J,F,I,hg,high.w2,lm,la,y,t]
   ·linarith only[lev,D,B,K,A,uv,ue,ya,J,F,hg,high.w2,lm,la,y,t,l,M]
   ·linarith only[lev,D,R,B,K,A,uv,ya,J,F,I,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,R,B,K,A,uv,ya,J,F,hg,high.w2,high.w5,lm,la,y,t,l]
   ·rcases splitGap53 Q (by decide) (22) with s0|s0
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 Q (by decide) (21) with s2|s2
      ·linarith only[lev,D,R,h.q.hv.1,B,K,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only[lev,D,R,h.q.hv.1,K,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s2,s3]
       ·linarith only[lev,D,R,B,K,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s2,s3]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,R,B,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s0,s11,s13]
    ·linarith only[lev,D,N,K,A,ut,uv,ya,J,F,I,ie,high.eq,high.w2,la,y,t,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 Q (by decide) (20) with s1|s1
     ·linarith only[lev,D,N,h.q.ha,B,A,av,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·rcases splitGap53 Q (by decide) (21) with s6|s6
          ·linarith only[lev,D,N,h.q.ha,A,ut,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s5,s6]
          ·linarith only[lev,D,N,A,ut,cm,F,high.w2,high.w5,g,y,t,l,s0,s2,s5,s6]
         ·linarith only[lev,D,N,A,ut,cm,F,high.eq,lm,g,y,t,l,s0,s1,s2,s4,s5]
        ·linarith only[lev,D,N,B,A,ut,cm,F,high.eq,high.w5,lm,g,y,t,l,s0,s2,s4]
       ·linarith only[lev,N,B,A,ut,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s1,s2,s3]
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·linarith only[lev,D,N,B,A,ut,ya,cm,F,high.w5,lm,g,y,t,l,s0,s2,s3]
       ·linarith only[lev,D,N,A,ut,ya,cm,F,ie,high.w5,lm,g,y,t,l,s0,s2,s3]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,N,B,A,ut,ya,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,N,B,K,A,uv,ya,cm,F,I,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,N,B,K,A,uv,ya,cm,F,I,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,D,B,K,A,uv,ue,ya,F,I,high.w2,high.w5,lm,la,g,cg,y,M]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,D,B,K,A,uv,ue,ya,F,I,high.w2,high.w5,lm,la,g,cg,y,M]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,B,K,A,uv,ue,ya,cm,F,I,high.w2,high.w5,lm,la,cg,y,M]
end
section
theorem siteG128x0x60 {P:ℤ} (hp:128≤P):Rules53 .g P ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·linarith only[lev,I,re,h.so,A,un,B,J,ezr,erz,kz,l,y,s0]
   ·linarith only[lev,I,re,A,un,B,J,ez,ezr,erz,kz,t,l,y,s0]
  ·linarith only[lev,I,D,h.q.hr,A,un,yn,B,J,F,ezr,erz,kwz,t,y,h.oddLimit]
  ·linarith only[lev,I,D,h.q.hr,re,A,un,B,J,F,ezr,erz,kwz,t,y]
  ·linarith only[lev,I,D,h.q.hr,re,A,un,B,J,F,ezr,erz,kwz,t,y]
  ·linarith only[lev,I,h.q.he.2,h.so,A,B,J,F,ez,ezr,erz,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have M:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,I,F,h.q.hK,B,J,A,un,uv,h.q.hc,K,D,hg,her,y,s0]
   ·linarith only[lev,I,F,h.q.hK,h.q.ha,B,J,A,un,uv,ue,h.q.hc,K,D,hg,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,I,F,J,A,un,uv,ue,yn,cm,K,D,her,t,y,h.oddLimit,s0]
    ·linarith only[lev,M,I,F,h.q.ha,B,J,A,un,av,h.q.hc,K,D,hg,t,y,s0]
   ·linarith only[lev,M,I,B,J,A,un,uv,cm,K,D,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,M,I,B,J,A,un,uv,cm,K,D,ef,gr,her,y2,l]
   ·linarith only[lev,M,I,B,J,A,un,uv,ue,cm,K,D,gr,her,z3,y]
  ·linarith only[lev,I,F,B,J,A,un,uv,ue,cm,K,D,ef,gr,her,y]
  ·linarith only[lev,M,I,F,B,J,A,uv,cm,K,D,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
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
    ·linarith only[lev,I,D,N,B,re,J,A,uv,F,K,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,I,D,B,J,A,un,uv,F,K,hg,hs,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,D,N,B,re,J,A,uv,F,K,hs,rv,lmu,t,l,y,s0]
    ·linarith only[lev,I,D,B,re,J,A,uv,F,K,hg,hs,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,D,N,B,re,J,A,uv,cm,K,hs,rv,lmu,l,y,g,s0]
    ·linarith only[lev,I,D,B,re,J,A,uv,cm,K,hs,rv,lmu,t,y,g,s0]
   ·linarith only[lev,h.q.hi,I,B,J,A,ut,uv,ue,cm,K,hs,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,D,N,B,J,A,uv,F,K,h.q.hL,hg,hs,rv,y,h.limit,s0]
   ·linarith only[lev,I,D,B,re,J,A,uv,F,K,hs,rv,hL,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.so
  have M:=h.q.hc
  have N:=h.q.hi
  have Q:=h.vCases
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
   ·linarith only[lev,I,B,D,K,A,uv,M,J,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,I,B,D,K,A,uv,M,J,F,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,I,B,D,K,A,uv,M,J,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,N,I,B,D,K,A,uv,M,J,F,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,I,B,D,K,A,un,uv,M,J,hg,high.eq,high.w2,la,y,t,l]
   ·linarith only[lev,N,I,B,D,K,A,uv,M,J,F,hg,high.eq,high.w2,la,y,t]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=N;omega
     linarith only[lev,I,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,I,B,D,A,ut,uv,cm,J,F,high.w2,high.w5,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=N;omega
      linarith only[lev,I,B,D,A,ut,uv,cm,J,F,high.eq,high.w2,high.w5,g,y7,eq7,s01]
    ·linarith only[lev,I,B,D,K,A,un,uv,cm,J,F,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,I,B,D,K,A,un,uv,J,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,I,B,D,K,A,uv,J,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,I,B,D,A,ut,J,F,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=N;omega
     linarith only[lev,I,B,D,A,ut,J,F,high.eq,high.w2,high.w5,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,N,I,B,D,K,A,uv,J,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,I,B,D,K,A,uv,J,hg,high.eq,high.w2,lm,la,g,cg,y,s02]
   ·linarith only[lev,I,B,D,K,A,uv,cm,J,F,high.eq,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,I,B,D,K,A,uv,J,F,hg,high.eq,high.w2,lm,la,g,cg,y]
theorem siteG128x1x60 {P:ℤ} (hp:128≤P):Rules53 .g P ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,K,h.q.hv.1,re,A,ut,uk,ue,F,M,erz,t,l,x,y,B]
  ·linarith only[lev,K,h.q.hv.1,D,re,A,ut,ue,F,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hK,D,re,h.so,A,ue,F,cm,M,I,J,erz,t,y,B]
  ·linarith only[lev,K,D,h.so,A,ue,cm,M,I,J,ez,erz,kz,kwz,t,y,B]
  ·linarith only[lev,K,D,h.so,A,ut,uv,F,M,I,J,ez,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,N,K,h.q.hK,D,R,A,uk,Q,M,I,J,hg,her,y,B,s0,s1]
    ·have s16:1≤e:=by have:=F;omega
     linarith only[lev,F,N,K,h.q.hK,D,R,A,uv,ya,cm,M,I,J,her,y,B,s0,s11]
   ·linarith only[lev,F,h.b0,h.q.ha,D,R,A,un,uv,ue,ya,Q,cm,M,I,J,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,N,D,R,A,un,uv,Q,M,I,hg,her,t,y,x,B,s0]
    ·linarith only[lev,F,N,K,D,A,uv,ue,ya,cm,M,I,ef,her,t,y,x,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,F,N,D,R,A,un,uv,Q,M,I,J,ef,her,y,x,B,s0]
    ·linarith only[lev,F,N,K,D,re,A,uv,ya,cm,M,I,J,ef,her,t,y,B,s0]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0
    ·linarith only[lev,F,N,D,R,A,un,uv,Q,cm,M,J,ef,her,y2,l,B,s0]
    ·linarith only[lev,F,N,K,D,A,uv,ue,ya,cm,M,I,J,ef,her,z2,y2,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,F,N,D,R,A,un,uv,Q,M,I,J,hg,her,z3,y,B,s0]
    ·linarith only[lev,F,h.b0,K,D,R,A,uv,ue,ya,cm,M,I,J,her,z3,y,B,s0]
  ·linarith only[lev,F,N,D,A,un,uv,cm,M,I,J,hw,ef,gr,her,t,y,B]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,N,D,R,A,un,uv,Q,M,I,J,ef,her,t,y,B,s0]
   ·linarith only[lev,F,N,D,A,un,uv,ue,ya,cm,M,I,J,ef,gr,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.oddLimit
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
    ·linarith only[lev,F,I,h.q.ha,B,J,A,un,ue,ya,K,N,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,I,B,J,A,un,uv,K,N,hg,hs,rv,lmu,xmu,t,y,D,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,h.q.ha,B,re,J,A,ue,ya,K,N,hs,rv,lmu,xmu,t,l,y,s0]
    ·linarith only[lev,F,I,h.q.hv.2,B,J,A,uv,K,N,hg,hs,rv,xmu,t,l,y,D,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,B,re,J,A,ue,ya,cm,N,h.q.hL,hs,rv,hX,lmu,y,g,D,s0]
    ·linarith only[lev,F,I,h.q.hv.2,B,J,A,uv,K,N,hg,hs,rv,lmu,xmu,t,y,D,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,B,re,J,A,un,ue,cm,N,hs,hL,l,x,y,g,D,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,B,J,A,ue,ya,cm,N,hs,rv,l,x,y,g,D,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,h.q.ha,B,J,A,un,ue,ya,K,N,hg,hs,rv,hL,hX,g,y,s0]
   ·linarith only[lev,F,I,B,J,A,un,uv,cm,N,hs,rv,hX,lmu,xmu,g,y,D,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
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
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,I,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,F,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,I,F,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,J,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,D,N,B,K,A,ut,uv,ya,M,J,I,hg,high.eq,lm,la,y,t,x]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,h.bi,h.q.ha,B,A,av,ya,cm,J,F,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,h.bi,B,A,ut,ya,cm,J,F,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,h.bi,h.q.hv.2,B,K,A,uv,ya,cm,J,I,F,high.w2,high.w5,lm,g,y7,eq7]
    ·linarith only[lev,D,h.bi,B,K,A,un,uv,ya,cm,J,I,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,D,N,B,K,A,ut,uv,ya,J,I,F,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,D,N,B,K,A,uv,ya,J,I,F,high.eq,high.w2,lm,la,g,cg,y,h.oddLimit]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,N,B,K,A,uv,ya,cm,J,I,F,high.eq,high.w2,lm,la,cg,y,h.oddLimit]
