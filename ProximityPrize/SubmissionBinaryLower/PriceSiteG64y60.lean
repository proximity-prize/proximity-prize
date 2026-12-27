import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
  ·linarith only[h.q.hi,B,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·linarith only[lev,M,re,B,D,F,K,I,J,ezr,erz,az,ar,t,y,s01]
   ·linarith only[lev,A,ue,D,F,rb,K,I,J,ez,ezr,erz,ar,t,y,s01]
   ·linarith only[lev,M,B,ut,D,K,I,J,ezr,erz,az,ar,t,y,s0,s03]
   ·linarith only[lev,re,A,ue,D,rb,K,I,J,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,M,re,B,ut,D,K,I,J,ez,ezr,erz,az,t,y,s03]
   ·linarith only[lev,h.q.hi,re,A,un,D,K,I,J,ez,ezr,erz,ar,t,y,s03]
   ·linarith only[lev,h.q.he.2,A,ut,D,rb,K,I,J,ez,ezr,erz,ar,t,y,s03]
  ·linarith only[lev,M,h.q.hv.2,h.q.hr,ut,D,F,rb,K,I,J,ezr,erz,az,t,y]
  ·linarith only[lev,re,B,ut,ue,D,F,K,I,J,ezr,erz,az,ar,t,y]
  ·linarith only[lev,h.q.he.2,B,A,uv,av,uk,D,F,K,I,J,kz,kwz,t,y]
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
   ·linarith only[lev,M,h.q.hv.2,h.q.hK,J,F,Q,A,uv,h.q.hc,B,N,I,K,hg,her,y,s0]
   ·linarith only[lev,M,J,F,Q,D,A,av,uk,h.q.hc,B,N,I,K,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,M,h.q.hv.2,F,D,A,uv,cm,N,I,ef,her,lf,t,y,x,s0]
    ·linarith only[lev,h.q.hi,M,J,F,Q,D,A,uv,cm,N,I,ef,her,t,y,x,s0]
   ·linarith only[lev,M,J,F,Q,D,A,uv,cm,B,N,I,K,ef,gr,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,M,J,F,Q,D,A,uv,cm,B,N,K,ef,gr,her,z2,y2,l]
   ·linarith only[lev,M,J,F,D,A,uv,cm,B,N,I,K,ef,gr,her,lf,z3,y]
  ·linarith only[lev,M,F,D,A,uv,ue,cm,N,I,K,ef,gr,her,lf,t,y]
  ·linarith only[lev,M,J,F,Q,D,A,uv,cm,B,N,I,K,ef,gr,her,t,y]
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
    ·linarith only[lev,R,J,Q,D,K,B,A,av,ue,I,N,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,J,D,K,B,A,uv,ue,I,rb,N,hg,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,I,F,N,hg,hs,xmu,t,l,y,s0]
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,I,F,N,hg,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,cm,rb,N,hs,rv,lmu,x,y,g,s0]
    ·linarith only[lev,J,Q,D,K,B,A,uv,ue,I,F,N,hg,hs,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,R,J,re,K,B,A,ue,cm,N,hk,l,x,y,g,s0,s1]
     ·linarith only[lev,J,h.q.hv.1,D,re,K,B,ut,ue,cm,N,hs,l,x,y,g,s1]
    ·have s06:1≤e:=by have:=R;omega
     have s07:=hv s0
     linarith only[lev,R,J,D,K,B,ut,uv,cm,N,hs,rv,l,x,y,g,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,J,Q,D,K,B,A,uv,uk,ue,I,F,N,h.q.hL,hg,hs,hX,y,s0]
   ·linarith only[lev,J,D,K,B,A,uv,ue,I,rb,N,hs,rv,lmu,xmu,g,y,s0]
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
   ·linarith only[lev,Q,B,A,ut,uv,av,ue,S,I,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,K,Q,B,A,ut,av,ue,S,I,J,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,K,Q,N,B,h.q.hs,A,ut,av,S,I,D,hg,high.eq,la,y,t,l]
   ·rcases splitGap53 U (by decide) (28) with s0|s0
    ·linarith only[lev,Q,h.q.hv.1,N,B,A,ut,av,S,I,J,D,hg,high.eq,la,y,t,s0]
    ·linarith only[lev,K,Q,B,y0,A,ut,uv,cm,F,I,J,D,high.eq,la,y,t,s0]
   ·linarith only[lev,Q,B,A,M,ut,av,S,F,I,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 U (by decide) (21) with s0|s0
    ·linarith only[lev,K,Q,h.q.hv.1,B,A,ut,av,S,I,J,hg,high.eq,la,y,t,x,s0]
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,K,Q,y0,A,M,ut,uv,S,I,J,high.eq,la,y,t,x,s0,s3]
       ·rcases V high with ⟨s4,s41⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43,s44⟩|⟨s4,s41,s42,s43,s44⟩
        ·linarith only[lev,K,Q,B,y0,A,av,S,I,J,hg,high.eq,la,y,t,x,s0,s4]
        ·linarith only[lev,K,Q,B,A,ut,S,I,J,hg,high.eq,la,y,t,x,s0,s1,s4]
        ·linarith only[lev,K,Q,B,y0,A,ut,S,I,J,high.eq,y,t,x,s0,s1,s4,s42]
        ·linarith only[lev,K,Q,y0,A,ut,av,S,I,J,high.eq,lm,la,y,t,x,s0,s42]
        ·linarith only[lev,K,Q,y0,A,ut,av,S,I,J,high.eq,lm,la,y,t,x,s0,s42]
      ·linarith only[lev,Q,B,y0,A,M,ut,uv,cm,I,J,high.eq,la,y,t,x,s0,s2]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,A,ut,av,S,I,J,hg,high.eq,la,y,t,x,s0,s15]
   ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only[lev,N,B,A,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s01,s1]
     ·rcases splitGap53 U (by decide) (20) with s2|s2
      ·linarith only[lev,R,N,B,A,av,cm,I,D,high.w5,lm,g,y,t,l,s01,s2]
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·linarith only[lev,av,cm,F,I,D,ie,high.eq,high.w2,lm,g,y,t,l,s01,s3,s4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·rcases step53 i 0 with s6|s6
          ·rcases splitGap53 h.modT (by decide) (5) with s7|s7
           ·rcases step53 a (0) with s8|s8
            ·linarith only[lev,av,cm,I,D,high.eq,lm,g,y,t,l,s01,s11,s2,s4,s7,s8]
            ·linarith only[lev,B,cm,I,D,high.eq,lm,g,y,t,l,s01,s11,s3,s6,s7,s8]
           ·rcases step53 a (0) with s8|s8
            ·linarith only[lev,K,av,cm,F,I,D,high.eq,g,y,t,l,s11,s2,s4,s7,s8]
            ·rcases splitGap53 U (by decide) (21) with s9|s9
             ·exfalso;linarith only[lev,B,lm,g,s6,s8,s9]
             ·linarith only[lev,B,A,uv,av,cm,F,I,D,high.w5,g,y,t,l,s11,s7,s9]
          ·rcases splitGap53 h.modT (by decide) (5) with s7|s7
           ·linarith only[lev,ay,cm,I,D,ie,high.eq,g,y,t,l,s01,s2,s3,s4,s5,s6,s7]
           ·linarith only[lev,ay,cm,F,I,D,ie,high.eq,g,y,t,l,s11,s2,s3,s5,s6,s7]
         ·rcases splitGap53 U (by decide) (21) with s6|s6
          ·linarith only[lev,R,B,ya,S,F,I,D,hg,high.eq,lm,y,t,l,s01,s3,s5,s6]
          ·linarith only[lev,B,A,av,cm,F,I,D,high.w5,g,y,t,l,s01,s11,s3,s6]
       ·rcases splitGap53 U (by decide) (21) with s4|s4
        ·linarith only[lev,R,B,A,uv,cm,F,I,D,high.w5,lm,y,t,l,s01,s32,s4]
        ·rcases step53 e 0 with s5|s5
         ·linarith only[lev,uv,cm,F,I,D,ie,high.w5,g,y,t,l,s01,s11,s32,s4,s5]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
          ·rcases step53 i 0 with s7|s7
           ·linarith only[lev,uv,cm,F,I,D,high.eq,high.w5,g,y,t,l,s01,s11,s32,s4,s7]
           ·linarith only[lev,uv,ay,cm,F,I,D,high.eq,g,y,t,l,s01,s11,s4,s5,s6,s7]
          ·linarith only[lev,R,B,uv,ya,cm,F,I,D,high.w5,lm,g,y,t,l,s01,s11,s6]
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (20) with s2|s2
      ·exfalso;linarith only[lev,N,B,high.eq,g,s01,s2]
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,R,ut,av,cm,I,D,high.eq,high.w2,high.w5,g,y,t,l,s02,s03,s3]
       ·linarith only[lev,ut,av,cm,I,D,high.eq,g,y,t,l,s0,s02,s03,s1,s2,s3]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,R,ut,av,cm,I,D,high.eq,high.w2,g,y,t,l,s02,s03,s1,s11]
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 U (by decide) (20) with s3|s3
       ·exfalso;linarith only[lev,N,B,lm,g,s2,s3]
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·linarith only[lev,K,ut,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s03,s4,s5]
         ·linarith only[lev,K,ut,av,cm,I,D,high.eq,g,y,t,l,s03,s1,s3,s4,s5]
        ·rcases splitGap53 U (by decide) (21) with s5|s5
         ·linarith only[lev,B,ut,cm,I,D,high.eq,lm,y,t,l,s0,s03,s1,s2,s4,s5]
         ·rcases step53 e 0 with s6|s6
          ·linarith only[lev,K,ut,cm,I,D,high.w5,lm,g,y,t,l,s0,s03,s1,s5,s6]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s7|s7
           ·linarith only[lev,K,B,ut,ay,cm,I,D,high.w5,g,y,t,l,s0,s03,s1,s5,s7]
           ·rcases step53 a (4) with s8|s8
            ·linarith only[lev,K,ut,cm,I,D,high.eq,high.w5,g,y,t,l,s0,s03,s1,s5,s8]
            ·linarith only[lev,B,ut,cm,I,D,high.w5,lm,g,y,t,l,s0,s03,s1,s2,s8]
      ·exfalso;linarith only[B,s01,s1,s2]
     ·have s16:1≤e:=by have:=K;omega
      linarith only[lev,K,B,ut,cm,I,D,high.eq,high.w2,g,y,t,l,s03,s1,s11,s15]
    ·linarith only[lev,R,N,A,ut,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s03]
    ·linarith only[lev,R,N,A,ut,av,cm,I,D,high.w2,high.w5,lm,g,y,t,l,s03]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,B,A,uv,av,cm,F,I,J,D,high.w2,high.w5,lm,g,y7,eq7,s01]
     ·linarith only[lev,R,N,A,M,av,cm,I,J,D,high.eq,high.w2,g,y7,eq7,s02,s03]
     ·linarith only[lev,B,ut,uv,av,cm,F,I,J,D,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y7,eq7,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y7,eq7,s03]
    ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·linarith only[lev,B,A,uv,av,cm,F,I,J,D,high.w2,high.w5,lm,g,y,ge8,s01]
     ·linarith only[lev,N,A,M,uv,cm,I,J,D,high.eq,high.w2,high.w5,g,y,ge8,s02,s03]
     ·linarith only[lev,B,A,ut,av,cm,F,I,J,D,high.w2,high.w5,lm,g,y,ge8,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y,ge8,s03]
     ·linarith only[lev,N,B,A,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y,ge8,s03]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,Q,B,A,M,uv,av,F,I,J,D,high.eq,lm,la,g,cg,y,s0]
   ·linarith only[lev,K,Q,B,A,M,ut,av,I,D,high.eq,lm,la,g,cg,y,s0,s02]
   ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·exfalso;linarith only[s1,s2]
     ·rcases step53 i 0 with s3|s3
      ·linarith only[lev,N,B,av,F,I,J,D,high.eq,lm,g,cg,y,s0,s11,s21,s3]
      ·linarith only[lev,B,A,av,I,J,D,high.eq,high.w2,lm,g,cg,y,s0,s11,s21,s3]
    ·linarith only[lev,R,N,ut,av,I,J,D,high.eq,high.w2,g,cg,y,s0,s11,s12,s13]
    ·rcases W with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (42) with s3|s3
      ·linarith only[lev,B,ut,av,I,J,D,high.eq,high.w2,lm,g,cg,y,s0,s1,s13,s3]
      ·linarith only[lev,K,B,ut,I,J,D,high.w5,lm,g,cg,y,s0,s1,s13,s2,s3]
     ·have s26:1≤e:=by have:=K;omega
      linarith only[lev,K,B,ut,I,J,D,high.eq,high.w2,g,cg,y,s0,s13,s2,s21,s25]
    ·linarith only[lev,N,B,A,ut,av,I,J,D,high.w2,high.w5,lm,g,cg,y,s0,s13]
    ·linarith only[lev,N,B,A,ut,av,I,J,D,high.w2,high.w5,lm,g,cg,y,s0,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,Q,B,A,ut,av,F,I,J,D,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,Q,B,A,M,uv,av,F,I,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
   ·linarith only[lev,K,B,A,M,ut,av,cm,I,J,D,high.w2,high.w5,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,Q,N,B,A,M,uv,F,I,J,D,high.w2,high.w5,lm,la,g,cg,y]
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
  ·linarith only[h.q.hi,h.bi,D,A,un,yn,F,h.cz,ezr,erz,kz,l,x,y,B]
  ·linarith only[lev,h.q.hi,h.bi,D,A,un,yn,F,h.cz,I,J,ezr,erz,t,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,D,A,un,uv,yn,F,h.cz,I,J,erz,t,y,B]
  ·linarith only[lev,h.bi,h.q.hv.2,D,A,un,uv,yn,F,h.cz,I,J,erz,t,y,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.he.2,A,yn,F,h.cz,I,J,ez,ezr,kz,kwz,t,y]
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
   ·linarith only[lev,M,N,h.q.hK,B,J,A,un,uv,yn,h.q.hc,K,D,I,hg,y,s0]
   ·linarith only[lev,F,h.b0,h.q.ha,B,J,A,un,uv,yn,h.q.hc,K,D,I,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,M,J,A,un,uv,yn,cm,K,D,her,t,y,x,h.oddLimit,s0]
    ·linarith only[lev,F,h.b0,N,h.q.ha,B,J,A,uv,yn,h.q.hc,K,D,hg,t,y,x,s0]
   ·linarith only[lev,F,M,B,J,A,un,uv,yn,cm,K,D,I,gr,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,F,M,B,J,A,un,uv,yn,cm,K,I,ef,gr,her,y2,l]
   ·linarith only[lev,F,M,B,J,A,un,uv,yn,cm,K,D,I,gr,her,z3,y]
  ·linarith only[lev,F,M,B,J,A,un,uv,yn,cm,K,D,I,ef,gr,her,y]
  ·linarith only[lev,F,M,N,J,A,uv,yn,cm,K,D,I,ef,gr,her,t,y]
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
    ·linarith only[lev,F,N,B,I,A,un,uv,yn,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,B,I,A,un,uv,yn,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,N,B,I,A,uv,ue,yn,K,J,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,D,F,h.q.hv.2,B,I,A,uv,yn,K,J,hg,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,N,B,I,A,uv,ue,yn,cm,J,hs,rv,lmu,x,y,g,s0]
    ·linarith only[lev,D,F,B,I,A,uv,ue,yn,K,J,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,re,I,A,ut,ue,yn,cm,J,hs,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exfalso;linarith only[B,s07,s1]
     ·linarith only[lev,D,F,I,A,un,uv,yn,cm,J,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,F,N,B,I,A,un,uv,yn,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,F,B,I,A,un,uv,yn,cm,J,hs,rv,hX,lmu,g,y,s0]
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
   ·linarith only[lev,R,K,A,N,I,uv,ay,M,J,hg,high.eq,hw,la,y,t,l,x]
   ·linarith only[lev,R,K,A,N,I,uv,ay,M,J,B,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,R,K,A,N,I,uv,ay,M,J,F,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,D,R,K,A,N,I,uv,ay,M,J,B,F,hg,high.eq,la,y,t]
   ·linarith only[lev,R,K,A,N,I,un,uv,ay,M,J,hg,high.eq,la,y,t,l,x]
   ·rcases splitGap53 V (by decide) (21) with s0|s0
    ·linarith only[lev,R,K,h.q.ha,A,N,ut,av,yn,M,J,B,hg,high.eq,y,t,x,s0]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,R,N,I,av,yn,M,J,B,hg,ie,high.eq,la,y,t,x,s1,s3]
       ·rcases U high with ⟨s4,s41⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43,s44⟩|⟨s4,s41,s42,s43,s44⟩
        ·rcases h.uCases with s5|⟨s50,s51,s52,s53,s54⟩
         ·linarith only[lev,R,A,N,yn,M,J,B,hg,high.eq,la,y,t,x,s1,s2,s4,s5]
         ·linarith only[lev,D,R,A,N,uv,ay,M,J,B,hg,high.eq,y,t,x,s1,s4,s52]
        ·rcases splitGap53 V (by decide) (22) with s5|s5
         ·linarith only[lev,R,A,ut,yn,M,J,B,hg,high.eq,la,y,t,x,s1,s2,s4,s5]
         ·linarith only[lev,D,R,N,ut,uv,av,yn,M,J,B,high.eq,la,y,t,x,s1,s5]
        ·linarith only[lev,D,R,N,ut,ay,M,J,B,high.eq,la,y,t,x,s0,s1,s4,s42]
        ·linarith only[lev,D,R,N,ut,av,yn,M,J,B,high.eq,y,t,x,s0,s1,s3,s41]
        ·linarith only[lev,D,R,N,ut,av,yn,M,J,B,high.eq,y,t,x,s0,s1,s3,s41]
      ·rcases U high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩
       ·linarith only[lev,N,av,yn,cm,J,B,ie,high.eq,la,g,y,t,x,s0,s1,s2,s3]
       ·linarith only[lev,N,ut,yn,cm,J,B,ie,high.eq,la,g,y,t,x,s0,s1,s2,s3]
       ·linarith only[lev,R,A,N,ut,av,yn,cm,J,B,high.eq,y,t,x,s0,s1,s2,s32]
       ·linarith only[lev,R,N,ut,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s31]
       ·linarith only[lev,R,N,ut,av,yn,M,J,B,high.eq,la,y,t,x,s0,s1,s2,s31]
     ·have s16:1≤e:=by have:=D;omega
      rcases splitGap53 V (by decide) (22) with s2|s2
      ·exfalso;linarith only[lev,A,hg,high.eq,t,s11,s13,s2]
      ·linarith only[lev,D,I,un,uv,ay,cm,J,B,ie,high.eq,la,g,y,t,x,s11,s2]
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·exfalso;linarith only[s0,s1]
     ·rcases splitGap53 V (by decide) (20) with s2|s2
      ·linarith only[lev,Q,A,uv,av,ay,cm,J,F,high.w2,high.w5,lm,g,y,t,l,s0,s2]
      ·linarith only[lev,Q,K,av,ay,cm,J,F,high.eq,high.w2,lm,g,y,t,l,s0,s11,s2]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 V (by decide) (20) with s2|s2
      ·linarith only[lev,Q,K,ut,av,yn,cm,J,F,high.eq,high.w2,g,y,t,l,s02,s1,s2]
      ·linarith only[lev,Q,ut,av,yn,cm,J,F,high.eq,high.w2,lm,g,y,t,l,s0,s1,s2]
     ·have s16:1≤e:=by have:=D;omega
      rcases splitGap53 V (by decide) (21) with s2|s2
      ·linarith only[lev,Q,K,ut,av,yn,cm,J,F,high.eq,g,y,t,l,s02,s1,s11,s2]
      ·linarith only[lev,D,Q,ut,uv,ay,cm,J,F,high.eq,high.w2,g,y,t,l,s11,s15,s2]
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,Q,h.q.ha,A,I,av,yn,cm,J,F,high.eq,lm,g,y,t,l,s01,s1]
     ·have s16:1≤e:=by have:=D;omega
      exfalso;linarith only[D,A,high.w2,s02,s1,s11]
    ·linarith only[lev,D,Q,ut,ay,cm,J,F,ie,high.eq,lm,g,y,t,l,s0,s01,s02]
    ·linarith only[lev,D,Q,ut,ay,cm,J,F,ie,high.eq,lm,g,y,t,l,s0,s01,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩
      ·exfalso;linarith only[s0,s1]
      ·linarith only[lev,Q,K,A,av,ay,cm,J,B,F,high.w2,high.w5,lm,g,y7,eq7,s0,s11]
     ·linarith only[lev,D,Q,A,ut,uv,ay,cm,J,B,F,high.eq,high.w2,g,y7,eq7,s0,s02]
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·linarith only[lev,Q,A,ut,av,ay,cm,J,B,F,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·have s16:1≤e:=by have:=D;omega
       linarith only[lev,D,Q,A,ut,ay,cm,J,B,F,high.eq,high.w2,g,y7,eq7,s1,s11,s15]
     ·linarith only[lev,D,Q,ut,ay,cm,J,B,F,ie,high.eq,high.w2,high.w5,g,y7,eq7,s0,s02]
     ·linarith only[lev,D,Q,ut,ay,cm,J,B,F,ie,high.eq,high.w2,high.w5,g,y7,eq7,s0,s02]
    ·linarith only[lev,D,Q,A,I,un,uv,ay,cm,J,B,F,high.eq,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,R,K,A,N,I,uv,ay,J,B,F,high.eq,la,g,cg,y,s0]
   ·linarith only[lev,D,R,K,A,N,I,uv,ay,J,F,high.eq,la,g,cg,y,s0,s02]
   ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·exfalso;linarith only[s1,s2]
     ·linarith only[lev,Q,K,A,av,yn,J,B,F,high.eq,high.w2,lm,g,cg,y,s0,s1,s21]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,D,Q,ut,av,yn,J,B,F,high.eq,high.w2,g,cg,y,s0,s1,s12,s2]
     ·have s26:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,A,ut,ay,J,B,F,high.eq,high.w2,g,cg,y,s0,s2,s21,s25]
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,Q,A,ut,av,yn,J,B,F,high.eq,high.w2,lm,g,cg,y,s0,s1,s2]
     ·have s26:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,A,ut,ay,J,B,F,high.eq,high.w2,g,cg,y,s0,s2,s21,s25]
    ·linarith only[lev,D,Q,ut,ay,J,B,F,ie,high.eq,lm,g,cg,y,s0,s1,s11,s12]
    ·linarith only[lev,D,Q,ut,ay,J,B,F,ie,high.eq,lm,g,cg,y,s0,s1,s11,s12]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,R,K,A,N,I,uv,ay,J,B,F,high.eq,la,g,cg,y,s0]
   ·linarith only[lev,D,Q,A,N,ut,uv,av,ay,cm,J,high.eq,high.w2,g,y,s0,s02,s03]
   ·linarith only[lev,D,Q,A,N,I,uv,ay,cm,J,B,F,high.eq,high.w2,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,R,A,N,I,uv,ue,ay,J,B,F,high.eq,high.w2,la,g,cg,y]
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
