import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rA64y60p0 {P:ℤ} (hp:64≤P):Rules53 .a P ⟨1449635404,1418154908,-1331595452,396648445,703351795,-613041867,-11252177,0,431000171,0,20000000,169428820,-632806255,206882202,28902043,0,34480014⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.cz
  have K:=h.oddLimit
  have M:=h.q.hi
  have N:=h.q.he.1
  have Q:=h.so
  have R:=h.bi
  have S:=h.pay.floor
  have U:=h.q.hr
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,M,Q,B,A,ue,yn,D,J,ezr,erz,kz,kwz,l,y,K]
  ·linarith only[lev,M,Q,B,A,ue,yn,D,rb,ezr,erz,kz,kwz,l,qz,y,K]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,R,U,N,B,ur,yn,D,rb,J,F,erz,az,ar,t,y,K,s0x,s0x1]
   ·linarith only[lev,R,U,N,B,A,ur,D,rb,J,F,ezr,erz,ar,t,y,s0x1]
   ·linarith only[lev,R,U,N,B,A,ur,D,rb,J,F,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,R,N,B,A,ur,yn,D,rb,J,F,ezr,erz,ar,t,y,K,s0x3]
   ·linarith only[lev,R,U,h.q.ha,N,B,A,ur,D,J,F,ezr,erz,az,t,y,s0x3]
   ·linarith only[lev,M,R,h.q.hv.2,A,un,D,rb,J,F,ez,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,R,U,N,B,A,ur,D,rb,J,F,ezr,erz,ar,t,y,s0x3]
  ·linarith only[lev,Q,B,A,ur,ue,yn,D,rb,F,ezr,erz,kz,t,qz,y,K]
  ·linarith only[lev,R,N,Q,B,A,ur,yn,D,rb,J,F,ezr,erz,t,y,K]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,M,I,Q,B,uv,av,uk,D,J,F,ez,kz,kwz,t,y,s0x1]
   ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
    ·linarith only[lev,M,R,B,ut,uk,D,J,F,ez,kz,kwz,t,y,s0x,s1x]
    ·linarith only[lev,M,R,B,ut,uv,uk,D,J,F,ez,kz,kwz,t,y,s0x,s1x]
   ·linarith only[lev,M,I,Q,B,A,ut,uv,D,J,F,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,M,I,Q,B,A,ut,uv,D,J,F,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,M,I,Q,B,A,ut,uv,D,J,F,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,M,I,Q,B,A,ut,uv,D,J,F,kz,kwz,t,y,s0x1,s0x3]
   ·linarith only[lev,I,Q,B,A,ut,uv,D,S,J,F,kz,kwz,t,y,s0x1,s0x3]
  ·linarith only[lev,h.q.ha,I,Q,B,A,ue,D,S,F,ez,ezr,kz,kwz,t,qz,y]
  ·linarith only[lev,I,Q,B,A,uv,uk,ue,D,S,J,F,kz,kwz,az,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.pay.pos
  have J:=h.q.he.2
  have K:=h.q.ha
  have M:=h.q.hi
  have N:=h.b0
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,N,h.q.hv.2,h.q.hK,K,J,h.so,A,uv,D,cm,B,Q,F,her,lf,y,s0x]
   ·linarith only[lev,M,N,J,h.so,I,A,uv,av,uk,D,cm,B,Q,F,her,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,N,K,I,A,uv,ue,D,cm,B,Q,F,ef,her,lf,t,y,s0x]
   ·linarith only[lev,M,N,K,J,h.so,I,A,uv,av,D,cm,Q,F,her,t,y,s0x]
  ·linarith only[lev,M,N,K,A,uv,uk,D,cm,B,Q,ef,gr,her,lf,t,l,y]
  ·linarith only[lev,M,N,A,ut,uv,av,D,cm,B,Q,F,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hi
  have Q:=h.q.ha
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=N;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,N,I,Q,D,J,B,A,av,ue,R,F,K,hg,hs,lmu,t,y,s0x]
    ·linarith only[lev,I,D,J,B,A,uv,ue,R,rb,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,N,I,Q,D,J,B,A,av,ue,R,F,K,hg,hs,t,l,y,s0x]
    ·linarith only[lev,I,Q,D,J,B,A,uv,ue,R,F,K,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,I,Q,D,J,B,A,uv,av,ue,R,cm,F,K,hs,lmu,t,y,s0x]
    ·linarith only[lev,I,Q,D,J,B,A,uv,ue,R,F,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,N,I,J,B,A,uk,ue,cm,rb,K,hk,rv,l,y,g,s1x]
     ·have s1x6:1≤e:=by have:=N;omega
      have s1x7:=hv s1x
      linarith only[lev,N,I,D,J,B,ut,uv,ue,cm,K,hk,rv,l,y,g,s1x7]
    ·linarith only[lev,I,Q,J,B,uv,uk,ue,cm,rb,K,hk,rv,l,y,g,s0x,s0x2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,I,Q,D,J,B,A,uv,uk,ue,R,cm,F,K,hs,hL,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,I,Q,D,J,B,A,uv,ue,cm,F,K,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,I,D,J,B,A,uv,ue,cm,rb,K,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,I,D,J,B,A,uv,ue,rb,K,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩
      ·rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩
       ·linarith only[lev,N,I,J,B,A,uk,ue,rb,K,hk,rv,y,s0x,s1x,s2x,s2x1,s4x]
       ·have s4x6:1≤e:=by have:=N;omega
        have s4x7:=hv s4x
        linarith only[lev,N,I,D,J,B,A,uv,ue,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x7]
      ·linarith only[lev,I,Q,J,B,uv,ue,rb,K,hk,rv,y,s0x,s1x,s2x,s2x1,s3x,s3x1,s3x2]
     ·linarith only[lev,I,D,J,B,A,uv,ue,cm,rb,K,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.pay.pos
  have F:=h.cz
  have I:=h.pay.floor
  have J:=h.q.hi
  have K:=h.q.ha
  have M:=h.bi
  have N:=h.q.hc
  have Q:=h.q.hL
  have R:=h.q.hp
  have S:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[lev,S,B,D,A,ut,uv,av,ue,N,I,F,hg,high.eq,la,y,t,l]
   ·linarith only[lev,J,S,K,B,D,ut,av,ue,N,I,F,Q,hg,high.eq,la,y,t]
   ·linarith only[lev,S,K,B,D,A,ut,av,N,I,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,S,K,B,D,A,uv,av,ue,N,I,F,Q,hg,high.eq,lm,la,y]
   ·linarith only[lev,S,K,B,D,A,uv,ue,N,cm,I,F,high.eq,high.w2,lm,la,y,l]
   ·linarith only[lev,J,S,K,B,D,A,ut,av,N,F,Q,hg,high.eq,lm,la,y,t]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,M,K,B,D,av,cm,I,F,high.w2,high.w5,lm,la,g,y,t,l,s0x1]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 R (by decide) (20) with s2x|s2x
      ·linarith only[lev,M,h.q.hv.2,K,ut,av,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s0x2,s0x3,s2x]
      ·rcases step53 k (53) with s3x|s3x
       ·linarith only[lev,M,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s0x2,s0x3,s1x,s2x,s3x]
       ·rcases splitGap53 R (by decide) (21) with s4x|s4x
        ·linarith only[lev,M,K,B,D,A,av,cm,F,high.w2,g,y,t,l,s0x2,s0x3,s1x,s3x,s4x]
        ·linarith only[lev,J,M,K,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s0x2,s0x3,s1x,s4x]
     ·have s1x6:1≤e:=by have:=J;omega
      linarith only[lev,J,M,ut,av,cm,F,high.eq,high.w2,high.w5,la,g,y,t,l,s0x2,s0x3,s1x1]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 R (by decide) (20) with s2x|s2x
      ·linarith only[lev,J,M,B,A,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x3,s2x]
      ·rcases step53 w (85) with s3x|s3x
       ·linarith only[lev,J,M,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x3,s1x,s2x,s3x]
       ·rcases step53 i 0 with s4x|s4x
        ·rcases splitGap53 R (by decide) (21) with s5x|s5x
         ·linarith only[lev,M,K,B,A,av,cm,F,high.eq,lm,g,y,t,l,s0x3,s1x,s3x,s4x,s5x]
         ·rcases step53 w (89) with s6x|s6x
          ·linarith only[lev,J,M,B,ut,cm,F,high.eq,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s5x,s6x]
          ·rcases splitGap53 R (by decide) (22) with s7x|s7x
           ·linarith only[lev,M,K,B,A,av,cm,F,high.eq,lm,g,y,t,l,s0x3,s1x,s4x,s6x,s7x]
           ·rcases step53 w (93) with s8x|s8x
            ·linarith only[lev,J,M,B,ut,cm,F,high.eq,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s7x,s8x]
            ·rcases splitGap53 R (by decide) (23) with s9x|s9x
             ·linarith only[lev,M,K,B,A,av,cm,F,high.eq,lm,g,y,t,l,s0x3,s1x,s4x,s8x,s9x]
             ·rcases step53 w (97) with s10x|s10x
              ·linarith only[lev,J,M,B,ut,cm,F,high.eq,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s9x,s10x]
              ·rcases splitGap53 R (by decide) (24) with s11x|s11x
               ·linarith only[lev,M,B,A,ut,av,cm,F,high.eq,lm,g,y,t,l,s0x3,s1x,s4x,s10x,s11x]
               ·rcases step53 w (101) with s12x|s12x
                ·linarith only[lev,J,M,ut,av,cm,F,high.eq,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s11x,s12x]
                ·rcases splitGap53 R (by decide) (25) with s13x|s13x
                 ·linarith only[lev,J,M,B,A,ut,av,cm,F,high.eq,lm,g,y,t,l,s0x3,s1x,s12x,s13x]
                 ·rcases step53 w (105) with s14x|s14x
                  ·linarith only[lev,J,M,ut,av,cm,F,high.eq,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s13x,s14x]
                  ·linarith only[lev,J,M,B,A,ut,av,cm,F,high.eq,high.w5,lm,g,y,t,l,s0x3,s1x,s14x]
        ·linarith only[lev,M,B,ut,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s0x1,s0x3,s1x,s2x,s4x]
     ·have s1x6:1≤e:=by have:=J;omega
      linarith only[lev,J,M,B,ut,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x3,s1x,s1x1,s1x5]
    ·linarith only[lev,K,D,ut,av,cm,F,high.w2,high.w5,lm,la,g,y,t,l,s0x2,s0x3,s0x4]
    ·linarith only[lev,J,K,D,ut,av,cm,F,high.w2,high.w5,lm,la,g,y,t,l,s0x3,s0x4]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,S,B,D,A,ut,av,cm,I,F,Q,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,S,B,D,A,uv,av,N,cm,I,F,Q,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,S,h.so,D,A,uv,uk,ue,F,Q,high.eq,hw,high.w2,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,S,h.so,D,A,uv,ue,I,F,Q,high.eq,hw,high.w2,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,S,D,A,uv,ue,N,cm,I,F,Q,high.eq,hw,high.w2,la,lb,cg,y]
theorem rA64y60p1 {P:ℤ} (hp:64≤P):Rules53 .a P ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.q.hi
  have B:=h.q.hc
  have D:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,A,K,D,ue,yn,B,M,ezr,erz,kz,kwz,l,y,J]
  ·linarith only[lev,A,h.bi,K,D,ue,yn,B,cm,ezr,erz,kz,l,qz,y,J]
  ·linarith only[lev,A,h.bi,h.q.he.1,D,uv,ur,yn,B,M,F,ezr,erz,t,y,J]
  ·linarith only[lev,A,K,D,uv,ur,ue,yn,B,F,erz,kz,t,qz,y,J]
  ·linarith only[lev,A,K,D,uv,ur,ue,yn,B,M,F,erz,kz,t,y,J]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
    ·linarith only[lev,A,I,K,uv,uk,B,M,F,kz,kwz,t,y,s0x,s1x]
    ·linarith only[lev,A,I,K,uv,uk,B,M,F,kz,kwz,t,y,s0x,s1x1]
   ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
    ·linarith only[lev,A,h.bi,ut,uk,B,M,F,ez,kz,kwz,t,y,s0x,s1x]
    ·linarith only[lev,A,h.bi,ut,uv,uk,B,M,F,ez,kz,kwz,t,y,s0x,s1x]
   ·linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,A,I,K,ut,uv,uk,B,M,F,kz,kwz,t,y,s0x1,s0x2]
  ·linarith only[lev,A,I,K,D,ue,B,F,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,A,I,K,D,uv,uk,ue,B,M,F,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hL
  have F:=h.oddLimit
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,J,h.q.hK,h.q.he.2,K,A,un,uv,I,cm,M,D,her,y,s0x]
   ·linarith only[lev,B,J,h.q.ha,h.q.he.2,K,A,uv,av,uk,I,cm,M,D,her,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,B,J,K,A,un,uv,yn,I,cm,M,D,her,t,y,F,s0x]
   ·linarith only[lev,B,J,h.q.ha,K,A,uv,av,uk,I,cm,M,D,her,t,y,s0x]
  ·linarith only[lev,B,J,K,A,un,uv,yn,cm,M,D,gr,her,t,l,y,F]
  ·linarith only[lev,B,J,h.q.hv.2,K,A,uv,ue,yn,cm,M,D,gr,her,t,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.b0
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=B;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,B,F,N,D,I,A,av,uk,ue,K,J,hg,hs,lmu,t,y,s0x]
    ·linarith only[lev,B,F,D,I,A,uv,ue,K,J,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,B,F,N,D,I,A,av,uk,ue,K,J,hg,hs,t,l,y,s0x]
    ·linarith only[lev,B,F,D,I,A,uv,ue,K,J,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,B,F,N,D,I,A,uv,ue,K,cm,J,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,B,F,D,I,A,uv,ue,K,J,hg,hk,rv,lmu,t,y,s0x]
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,B,F,I,A,uv,uk,ue,cm,J,hk,rv,l,y,g,s1x]
     ·have s1x6:1≤e:=by have:=B;omega
      have s1x7:=hv s1x
      linarith only[lev,B,F,D,I,A,ut,ue,cm,J,hk,rv,l,y,g,s1x7]
    ·linarith only[lev,B,F,I,A,uv,ue,cm,J,hk,rv,hL,l,y,g,s0x,s0x1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,B,F,N,D,I,A,uv,ue,K,cm,J,hs,hL,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,B,F,D,I,A,uv,ue,cm,J,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,B,F,D,I,A,uv,ue,cm,J,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,B,F,D,I,A,uv,ue,J,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩
      ·rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩
       ·linarith only[lev,B,F,I,A,uv,uk,ue,J,hk,rv,y,s0x,s1x,s2x,s2x1,s4x]
       ·have s4x6:1≤e:=by have:=B;omega
        have s4x7:=hv s4x
        linarith only[lev,B,F,D,I,A,ut,ue,J,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x7]
      ·linarith only[lev,B,F,I,A,uv,ue,J,hk,rv,hL,y,s0x,s1x,s2x,s2x1,s3x,s3x1]
     ·linarith only[lev,B,F,D,I,A,uv,ue,cm,J,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.cz
  have I:=h.q.ha
  have J:=h.bi
  have K:=h.q.hp
  have M:=h.q.hc
  have N:=h.q.hL
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[lev,Q,D,ut,uv,av,uk,ue,M,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,B,Q,D,h.q.hs,ut,uv,av,M,F,N,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,Q,D,h.q.hs,um,ut,uv,av,M,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,B,Q,D,A,ut,uv,av,ue,M,F,N,hg,high.eq,lm,la,y]
   ·linarith only[lev,B,Q,A,uv,uk,ur,ue,M,cm,F,high.eq,high.w2,lm,la,y,l]
   ·linarith only[lev,B,Q,h.q.hv.1,D,h.so,ut,av,M,F,N,hg,high.eq,lm,la,y,t]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith only[lev,B,J,D,uv,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·linarith only[lev,B,J,I,D,av,cm,F,high.eq,high.w5,lm,g,y,t,l,s0x,s1x1]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 K (by decide) (20) with s2x|s2x
      ·linarith only[lev,B,J,I,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x2,s2x]
      ·rcases step53 k (53) with s3x|s3x
       ·linarith only[lev,B,J,I,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s0x2,s3x]
       ·rcases splitGap53 K (by decide) (21) with s4x|s4x
        ·linarith only[lev,B,J,I,A,av,cm,F,high.w2,lm,la,g,y,t,l,s0x2,s3x,s4x]
        ·linarith only[lev,B,J,I,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s0x2,s1x,s4x]
     ·have s1x6:1≤e:=by have:=B;omega
      linarith only[lev,B,J,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x2,s1x1,s1x6]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 K (by decide) (20) with s2x|s2x
      ·linarith only[lev,B,J,I,D,A,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s2x]
      ·rcases step53 w (85) with s3x|s3x
       ·linarith only[lev,B,J,I,A,av,M,cm,F,high.w2,lm,y,t,l,s1x,s2x,s3x]
       ·rcases step53 i 0 with s4x|s4x
        ·rcases splitGap53 K (by decide) (21) with s5x|s5x
         ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s3x,s5x]
         ·rcases step53 w (89) with s6x|s6x
          ·linarith only[lev,B,J,I,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s5x,s6x]
          ·rcases splitGap53 K (by decide) (22) with s7x|s7x
           ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s6x,s7x]
           ·rcases step53 w (93) with s8x|s8x
            ·linarith only[lev,B,J,I,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s7x,s8x]
            ·rcases splitGap53 K (by decide) (23) with s9x|s9x
             ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s8x,s9x]
             ·rcases step53 w (97) with s10x|s10x
              ·linarith only[lev,B,J,I,A,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s9x,s10x]
              ·rcases splitGap53 K (by decide) (24) with s11x|s11x
               ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s10x,s11x]
               ·rcases step53 w (101) with s12x|s12x
                ·linarith only[lev,B,J,A,ut,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s11x,s12x]
                ·rcases splitGap53 K (by decide) (25) with s13x|s13x
                 ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s12x,s13x]
                 ·rcases step53 w (105) with s14x|s14x
                  ·linarith only[lev,B,J,A,ut,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s13x,s14x]
                  ·rcases splitGap53 K (by decide) (26) with s15x|s15x
                   ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s14x,s15x]
                   ·rcases step53 w (109) with s16x|s16x
                    ·linarith only[lev,B,J,A,ut,av,cm,F,high.eq,high.w2,lm,g,y,t,l,s1x,s15x,s16x]
                    ·rcases splitGap53 K (by decide) (27) with s17x|s17x
                     ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s16x,s17x]
                     ·rcases step53 w (113) with s18x|s18x
                      ·linarith only[lev,B,J,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s1x,s17x,s18x]
                      ·rcases splitGap53 K (by decide) (28) with s19x|s19x
                       ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s18x,s19x]
                       ·rcases step53 w (117) with s20x|s20x
                        ·linarith only[lev,B,J,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s1x,s19x,s20x]
                        ·rcases splitGap53 K (by decide) (29) with s21x|s21x
                         ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s20x,s21x]
                         ·rcases step53 w (121) with s22x|s22x
                          ·linarith only[lev,B,J,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s1x,s21x,s22x]
                          ·rcases splitGap53 K (by decide) (30) with s23x|s23x
                           ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s22x,s23x]
                           ·rcases step53 w (125) with s24x|s24x
                            ·linarith only[lev,B,J,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s1x,s23x,s24x]
                            ·rcases splitGap53 K (by decide) (31) with s25x|s25x
                             ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s24x,s25x]
                             ·rcases step53 w (129) with s26x|s26x
                              ·linarith only[lev,B,J,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s1x,s25x,s26x]
                              ·rcases splitGap53 K (by decide) (32) with s27x|s27x
                               ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,lm,g,y,t,l,s1x,s26x,s27x]
                               ·linarith only[lev,B,J,I,D,A,av,cm,F,high.eq,high.w5,lm,g,y,t,l,s1x,s27x]
        ·linarith only[lev,J,I,D,A,uv,av,cm,F,high.w2,high.w5,lm,la,g,y,t,l,s4x]
     ·have s1x6:1≤e:=by have:=B;omega
      linarith only[lev,B,J,D,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s1x,s1x5]
    ·linarith only[lev,B,J,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s0x1,s0x2]
    ·linarith only[lev,B,J,ut,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s0x1,s0x2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,B,Q,D,A,uv,av,M,cm,F,N,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only[lev,B,Q,D,A,uv,av,M,cm,F,N,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,B,Q,h.q.hK,h.so,A,uv,uk,ue,F,N,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,B,Q,h.so,A,uv,uk,ue,F,N,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,B,Q,h.so,A,uv,uk,ue,M,cm,F,N,high.eq,high.w2,la,cg,y]
theorem rA64y60p2 {P:ℤ} (hp:64≤P):Rules53 .a P ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.pay.floor
  have I:=h.q.he.1
  have J:=h.q.hv.2
  have K:=h.bi
  have M:=h.oddLimit
  have N:=h.cz
  have Q:=h.q.hi
  have R:=h.pay.pos
  have S:=h.q.ha
  have U:=h.q.he.2
  have V:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,Q,K,I,R,A,un,yn,B,N,ezr,erz,kz,l,y,M]
  ·linarith only[lev,Q,K,R,A,un,yn,B,rb,ezr,erz,kz,t,l,qz,y,M]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,K,J,S,I,uv,yn,B,F,N,D,ezr,erz,kz,t,y,M,s0x1]
   ·linarith only[lev,K,J,I,un,yn,B,rb,N,D,ezr,erz,ar,t,y,M,s0x,s0x1]
   ·linarith only[lev,K,J,I,A,un,yn,B,rb,N,D,ezr,erz,ar,t,y,M,s0x3]
   ·linarith only[lev,K,J,I,A,un,yn,ay,B,rb,N,D,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,Q,K,J,S,I,A,uv,yn,B,N,D,ezr,erz,t,y,M,s0x3]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[lev,K,J,h.q.hr,I,A,ay,B,rb,N,D,ezr,erz,ar,t,y,s0x3,s1x]
    ·linarith only[lev,K,J,h.q.hr,S,I,R,yn,B,N,D,ezr,erz,kz,t,y,s0x,s1x1]
    ·linarith only[lev,Q,K,I,A,un,yn,ay,B,N,D,ezr,erz,ar,t,y,s0x3,s1x]
   ·linarith only[lev,Q,K,J,I,A,un,ay,B,rb,N,D,ezr,erz,ar,t,y,s0x3]
  ·linarith only[lev,Q,K,J,S,uv,yn,B,F,rb,D,ezr,erz,kz,t,qz,y,M]
  ·linarith only[lev,K,J,S,I,uv,yn,B,F,rb,N,D,ezr,erz,kz,t,y,M]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
    ·linarith only[lev,Q,V,uv,av,uk,yn,B,N,D,ez,kz,kwz,t,y,s0x,s0x1,s1x]
    ·linarith only[lev,Q,K,V,R,av,uk,yn,B,N,D,ez,kwz,t,y,s0x,s0x1,s1x1]
   ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
    ·linarith only[lev,Q,K,R,ut,uv,av,ay,B,N,D,ez,kz,kwz,t,y,s0x,s1x]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·linarith only[lev,Q,K,R,ut,av,uk,yn,ay,B,N,D,ez,kz,t,y,s0x,s1x,s2x]
     ·rcases splitGap53 h.q.hp (by decide) (8) with s3x|s3x
      ·linarith only[lev,Q,K,R,ut,av,ay,B,N,D,ez,kz,t,y,s0x,s2x,s2x1,s3x]
      ·linarith only[lev,Q,K,R,ut,uv,av,uk,ay,B,N,D,ez,kz,t,y,s0x,s2x1,s3x]
   ·linarith only[lev,K,U,V,A,uv,ay,B,F,N,D,ez,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,K,U,V,A,uv,ay,B,F,N,D,ez,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,K,U,V,A,uv,ay,B,F,N,D,ez,kz,kwz,t,y,s0x1,s0x2]
   ·linarith only[lev,K,U,V,A,uv,ay,B,F,N,D,ez,kz,kwz,t,y,s0x1,s0x3]
   ·linarith only[lev,K,U,V,A,uv,ay,B,F,N,D,ez,kz,kwz,t,y,s0x1,s0x3]
  ·linarith only[lev,K,J,S,un,yn,B,F,rb,D,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,Q,K,S,A,uv,yn,B,F,rb,N,D,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.floor
  have B:=h.pay.pole.1
  have D:=h.q.hv.2
  have F:=h.q.hi
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hc
  have N:=h.b0
  have Q:=h.so
  have R:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0x|s0x
   ·linarith only[lev,F,N,D,h.q.hK,I,K,Q,uv,yn,M,cm,A,R,J,her,lf,y,s0x]
   ·linarith only[lev,F,N,D,I,K,Q,B,uv,yn,M,cm,A,R,J,her,lf,y,s0x]
  ·rcases hf with s0x|s0x
   ·linarith only[lev,F,N,D,I,Q,uv,yn,M,cm,A,R,J,her,lf,t,y,h.oddLimit,s0x]
   ·linarith only[lev,F,N,D,I,K,Q,B,uv,yn,M,cm,A,R,J,her,lf,y,s0x]
  ·linarith only[lev,F,N,D,I,Q,B,uv,yn,cm,A,R,ie,gr,her,lf,t,l,y]
  ·linarith only[lev,F,N,D,I,Q,B,uv,yn,cm,A,R,J,ie,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.pay.floor
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.hi
  have R:=h.q.ha
  have S:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,J,F,R,D,K,B,A,uv,yn,S,I,N,hg,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,J,F,R,D,K,B,A,uv,yn,S,I,N,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,J,F,R,D,K,B,A,uv,yn,S,I,N,hg,hs,rv,t,l,y,s0x]
    ·linarith only[lev,Q,J,F,R,D,K,A,uv,yn,S,I,N,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,J,R,D,K,B,A,uv,ue,yn,S,cm,rb,N,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,Q,J,F,R,D,K,A,uv,yn,S,I,N,hg,hk,rv,lmu,t,y,s0x]
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,J,F,re,K,B,A,uk,ue,yn,cm,N,hk,rv,l,y,g,s1x]
     ·have s1x6:1≤e:=by have:=Q;omega
      have s1x7:=hv s1x
      rcases splitGap53 h.q.hp (by decide) (0) with s2x|s2x
      ·linarith only[lev,Q,J,D,K,B,ut,uv,yn,cm,N,hk,rv,l,y,g,s1x7,s2x]
      ·linarith only[lev,Q,J,F,D,K,B,A,uv,yn,cm,N,hk,rv,l,y,g,s2x]
    ·linarith only[lev,J,F,re,K,B,uk,ue,yn,cm,N,hk,rv,l,y,g,s0x,s0x1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,J,R,D,K,B,A,uv,yn,S,cm,I,N,hs,rv,hL,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,Q,J,F,R,D,K,A,uv,yn,cm,I,N,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,J,D,K,B,A,uv,ue,yn,cm,rb,N,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,J,D,K,B,A,uv,ue,yn,rb,N,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩
      ·rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩
       ·linarith only[lev,J,F,re,K,B,A,uk,ue,yn,N,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x]
       ·have s4x6:1≤e:=by have:=Q;omega
        have s4x7:=hv s4x
        rcases splitGap53 h.q.hp (by decide) (0) with s5x|s5x
        ·linarith only[lev,Q,J,D,K,B,ut,uv,yn,N,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x7,s5x]
        ·linarith only[lev,Q,J,F,D,K,B,A,uv,yn,N,hk,rv,y,s1x,s1x1,s2x,s2x1,s5x]
      ·linarith only[lev,J,F,re,K,B,uk,ue,yn,N,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x,s3x1]
     ·linarith only[lev,J,D,K,B,A,uv,ue,yn,cm,rb,N,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have F:=h.q.hv.2
  have I:=h.cz
  have J:=h.pay.floor
  have K:=h.q.hc
  have M:=h.q.hL
  have N:=h.bi
  have Q:=h.b0
  have R:=h.q.hp
  have S:=h.q.hi
  have U:=h.q.ha
  have V:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[lev,Q,F,U,A,re,D,B,uv,yn,K,I,hg,high.eq,high.w2,la,y,t,l]
   ·linarith only[lev,Q,F,U,A,D,B,uv,av,yn,K,I,M,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,Q,F,U,A,D,B,uv,av,yn,K,I,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,Q,F,U,A,D,B,uv,ue,yn,K,I,M,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,Q,A,h.so,D,B,uv,ue,ay,K,cm,I,high.eq,high.w2,lm,la,y,t,l]
   ·rcases V with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,Q,F,A,h.so,D,ut,av,yn,K,I,M,hg,high.eq,high.w2,la,y,t,s0x]
    ·have s0x6:1≤e:=by have:=S;omega
     rcases splitGap53 R (by decide) (22) with s1x|s1x
     ·linarith only[lev,Q,F,A,D,B,uv,yn,K,I,M,hg,high.eq,la,y,t,s0x1,s0x3,s1x]
     ·rcases step53 w (84) with s2x|s2x
      ·linarith only[lev,Q,F,D,B,un,uv,yn,K,I,M,hg,ie,high.eq,la,y,t,s0x1,s1x,s2x]
      ·rcases splitGap53 R (by decide) (23) with s3x|s3x
       ·linarith only[lev,Q,F,A,D,B,uv,yn,K,I,M,hg,high.eq,la,y,t,s0x1,s0x3,s2x,s3x]
       ·linarith only[lev,Q,F,A,D,B,uv,yn,K,I,M,hg,high.eq,high.w2,la,y,t,s0x1,s0x3,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith only[lev,N,F,A,D,uv,av,ay,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x1,s1x]
     ·rcases splitGap53 R (by decide) (20) with s2x|s2x
      ·linarith only[lev,N,F,A,D,uv,av,ay,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x1,s2x]
      ·rcases splitGap53 h.modT (by decide) (0) with s3x|s3x
       ·linarith only[lev,N,F,A,D,uv,av,ay,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x1,s2x,s3x]
       ·rcases step53 w (85) with s4x|s4x
        ·linarith only[lev,N,A,av,ay,cm,J,I,high.w2,high.w5,lm,g,y,t,l,s0x1,s1x1,s2x,s4x]
        ·rcases splitGap53 R (by decide) (21) with s5x|s5x
         ·rcases step53 i 0 with s6x|s6x
          ·linarith only[lev,N,A,av,yn,cm,J,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x1,s1x1,s2x,s6x]
          ·rcases step53 k (53) with s7x|s7x
           ·linarith only[lev,N,F,A,av,yn,cm,J,I,high.eq,high.w2,lm,g,y,t,l,s0x1,s1x1,s2x,s7x]
           ·linarith only[lev,N,A,D,uv,av,ay,cm,J,I,high.w2,lm,g,y,t,l,s0x1,s5x,s6x,s7x]
         ·linarith only[lev,N,F,A,av,yn,cm,J,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x1,s1x1,s5x]
    ·rcases V with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 R (by decide) (20) with s2x|s2x
      ·linarith only[lev,N,F,U,B,av,yn,cm,I,high.eq,high.w2,g,y,t,l,s0x2,s0x3,s1x,s2x]
      ·rcases step53 k (53) with s3x|s3x
       ·linarith only[lev,N,F,ut,av,yn,cm,I,ie,high.eq,high.w2,g,y,t,l,s0x2,s0x3,s1x,s2x,s3x]
       ·rcases splitGap53 R (by decide) (21) with s4x|s4x
        ·linarith only[lev,N,F,A,D,B,av,yn,cm,I,high.w2,g,y,t,l,s0x2,s0x3,s1x,s3x,s4x]
        ·linarith only[lev,N,F,B,ut,av,yn,cm,I,high.eq,high.w2,g,y,t,l,s0x2,s0x3,s1x,s3x,s4x]
     ·have s1x6:1≤e:=by have:=S;omega
      rcases splitGap53 R (by decide) (21) with s2x|s2x
      ·linarith only[lev,N,F,A,ut,av,yn,cm,I,high.w2,g,y,t,l,s0x2,s0x3,s1x,s1x1,s2x]
      ·rcases step53 k (56) with s3x|s3x
       ·linarith only[lev,S,N,A,ut,ay,cm,I,high.eq,high.w2,g,y,t,l,s0x3,s1x,s1x1,s1x5,s2x,s3x]
       ·rcases splitGap53 R (by decide) (22) with s4x|s4x
        ·linarith only[lev,S,N,A,ut,uv,av,yn,cm,I,high.eq,high.w2,g,y,t,l,s0x2,s0x3,s3x,s4x]
        ·linarith only[lev,S,N,A,ut,ay,cm,I,high.eq,high.w2,g,y,t,l,s0x2,s0x3,s1x,s1x1,s1x5,s4x]
    ·rcases V with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,N,A,ut,av,yn,cm,I,high.eq,high.w2,lm,g,y,t,l,s0x,s0x1,s0x3,s1x]
     ·have s1x6:1≤e:=by have:=S;omega
      linarith only[lev,S,N,A,ut,ay,cm,I,high.eq,high.w2,high.w5,g,y,t,l,s0x3,s1x,s1x1,s1x5]
    ·linarith only[lev,N,F,A,D,ut,uv,av,yn,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x3]
    ·linarith only[lev,N,F,A,D,ut,uv,av,yn,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x3]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,Q,U,A,D,B,uv,ue,yn,K,cm,J,I,M,high.w2,lm,la,y7,eq7]
    ·linarith only[lev,Q,A,D,B,uv,ue,yn,ay,cm,J,I,M,high.eq,high.w2,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,Q,F,h.q.hK,h.so,D,B,uv,ue,yn,I,M,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,Q,F,A,h.so,D,B,uv,ue,ay,I,M,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,Q,F,A,re,D,B,uv,yn,K,cm,I,M,high.eq,hw,high.w2,la,cg,y]
