import ProximityPrize.SubmissionBinaryLower.AffineZero68

set_option Elab.async false
section Batch68PointP6463
set_option linter.all false

section UnitPriceSiteF32y60
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rF32y60p2:Rules53 .f 32 ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,B,J,A,un,D,I,ezr,erz,kz,kwz,t,l,y]
  ·linarith only[lev,B,J,h.q.he.1,A,un,yn,D,I,F,ezr,erz,kz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·linarith only[lev,B,J,ut,uv,uk,D,I,F,ez,kz,kwz,low,y,s0x]
   ·rcases h.zeros60 with ⟨s1x,s1x1⟩|⟨s1x,s1x1⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩
    ·rcases h.fix with s2x|⟨s2x,s2x1,s2x2⟩
     ·linarith only[lev,B,J,h.so,uv,D,I,F,ez,kz,kwz,y,s0x,s1x,s2x]
     ·linarith only[lev,B,J,h.so,uv,uk,D,I,F,ez,kwz,y,s0x,s1x,s2x1]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·linarith only[lev,B,h.so,ut,uv,uk,D,I,F,ez,kz,kwz,y,s0x,s2x]
     ·linarith only[lev,B,J,ut,uv,uk,D,I,F,ez,kz,y,s0x,s1x,s2x1]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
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
    ·linarith only[lev,I,F,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,t,l,y,s0x]
    ·linarith only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (7) with s1x|s1x
     ·linarith only[lev,I,F,B,J,A,ut,uv,N,K,hg,hk,lmu,t,y,s0x,s1x]
     ·linarith only[lev,D,I,F,J,A,uv,cm,K,ie,hk,lmu,l,y,g,s0x,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith only[lev,I,F,re,J,A,ut,ue,cm,K,hk,rv,l,y,g,s0x]
    ·have s0x6:1≤e:=by have:=D;omega
     have s0x7:=hv s0x
     rcases splitGap53 h.q.hp (by decide) (0) with s1x|s1x
     ·linarith only[lev,D,I,B,J,ut,uv,cm,K,hk,rv,l,y,g,s0x7,s1x]
     ·linarith only[lev,D,I,F,B,J,A,uv,cm,K,hk,rv,l,y,g,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,D,I,Q,B,J,A,uv,N,cm,K,hs,rv,hL,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,D,I,F,B,J,A,uv,cm,K,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,K,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith only[lev,I,F,re,J,A,ut,ue,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1≤e:=by have:=D;omega
       have s3x7:=hv s3x
       rcases splitGap53 h.q.hp (by decide) (0) with s4x|s4x
       ·linarith only[lev,D,I,B,J,ut,uv,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x7,s4x]
       ·linarith only[lev,D,I,F,B,J,A,uv,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x]
     ·linarith only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hv.2
  have K:=h.q.hc
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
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
   ·linarith only[lev,N,J,h.q.ha,B,A,uv,K,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,N,J,B,M,A,uv,K,I,F,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,N,B,M,A,uv,ue,K,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,D,N,J,h.q.ha,B,A,uv,K,I,F,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,D,N,B,M,A,un,uv,K,I,hg,high.eq,high.w2,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·linarith only[lev,N,J,h.q.ha,B,M,ut,av,K,I,F,hg,high.eq,la,y,t,s0x]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[lev,D,N,M,A,av,K,I,F,hg,ie,high.eq,la,y,t,s1x,s2x]
      ·linarith only[lev,D,M,A,uv,K,cm,I,F,ie,high.eq,high.w2,la,y,t,s1x,s2x]
     ·rcases R with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[lev,D,Q,M,uv,av,K,I,F,hg,high.eq,la,y,t,s0x,s2x,s3x]
       ·linarith only[lev,D,N,M,ut,av,K,I,F,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith only[lev,D,N,M,ut,av,K,I,F,high.eq,la,y,t,s0x,s2x,s3x,s3x2]
       ·linarith only[lev,D,M,ut,av,K,I,F,high.eq,high.w2,la,y,t,s0x,s1x,s2x,s3x1]
       ·linarith only[lev,D,M,ut,av,K,I,F,high.eq,high.w2,la,y,t,s0x,s1x,s2x,s3x1]
      ·have s2x6:1≤e:=by have:=D;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[lev,N,J,B,A,uv,K,I,F,hg,high.eq,la,y,t,s2x1,s2x3,s3x]
       ·linarith only[lev,D,Q,M,A,un,uv,cm,I,F,ie,high.eq,la,g,y,t,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith only[lev,D,Q,B,uv,av,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·linarith only[lev,Q,J,B,uv,av,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1]
    ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,Q,J,ut,av,cm,I,ie,high.eq,high.w2,la,g,y,t,l,s0x2,s1x]
     ·have s1x6:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,B,ut,cm,I,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5]
    ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,Q,B,ut,av,cm,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·have s1x6:1≤e:=by have:=D;omega
      linarith only[lev,D,Q,B,ut,cm,I,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5]
    ·linarith only[lev,Q,J,ut,cm,I,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
    ·linarith only[lev,Q,J,ut,cm,I,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,Q,B,M,A,uv,cm,I,F,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,D,Q,B,M,A,uv,cm,I,F,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,N,J,B,M,A,uv,ue,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,N,J,B,M,A,uv,ue,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,B,re,M,A,uv,ue,K,I,F,high.eq,hw,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPriceSiteF32y60

section UnitPointE3263
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPointE3263

section UnitFreshP6464
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitFreshP6464

section UnitPointP6463
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointP64_0_63 {P:ℤ} (hp0:64≤P):Rules53 .p P ⟨1821348635,1762610333,-1655559226,438615244,929273566,-520108643,-388549361,0,96334953,50,24886608,165561189,-416849892,75574461,12359761,24562174,48954062⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,kz,hz.hw,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,kz,hz.hw,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,hmin,ez,az,hz.hw,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,hmin,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d4x0]
      ·rcases step53 a (2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d4x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.floor,ut,rb,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,un,uv,rb,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,hmin,erz,hz.hw,z0x0,z0x1,d0x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ezr,erz,z0x0,z0x1,d1x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,hmin,ez,ezr,az,hz.hw,z0x0,z0x1,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hmin,ef,her,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ue,hmin,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,hk,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hmin,hs,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (63) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,high.eq,wax0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
      ·linarith only[h.q.he.2,d1x0,d2x0]
      ·rcases splitMultiple53 hwke (by decide) (48) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,d2x0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0,d4x0]
        ·rcases splitMultiple53 h4 (by decide) (8) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,hw,high.eq,wax0,wax1,wax2,d0x0,d5x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (51) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
      ·linarith only[h.q.he.2,d1x0,d2x0]
      ·rcases splitMultiple53 h4 (by decide) (16) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,ie,g0x0,wax0,wax1,wax2,wax3,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (4) with d4x0|d4x0
        ·linarith only[wax0,d3x0,d4x0]
        ·rcases splitMultiple53 hwke (by decide) (71) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d5x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hmin,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hmin,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (12) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hmin,hg,lm,d3x2,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x2,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (4) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x0,d2x0,d3x0]
        ·rcases splitGap53 h.modT (by decide) (15) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d4x0]
         ·rcases splitMultiple53 h4 (by decide) (36) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d5x0]
      ·linarith only[d0x0,d1x4]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,high.eq,d0x1,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitMultiple53 h4 (by decide) (28) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0,d3x0]
        ·rcases splitMultiple53 hwke (by decide) (79) with d4x0|d4x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,eq7,d3x0,d4x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
          ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,eq7,d0x1,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d2x0,d2x1,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
       ·rcases splitMultiple53 h.hd (by decide) (4) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d0x3,d1x0,d2x0,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hmin,lm,g0x0,d2x0]
     ·rcases splitMultiple53 h4 (by decide) (64) with d3x0|d3x0
      ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,lm,high.w2,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d3x0,d4x0]
       ·rcases splitMultiple53 h4 (by decide) (65) with d5x0|d5x0
        ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,lm,high.w2,g0x0,y,d0x0,d0x1,d0x2,d1x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,cm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPointP6463
end Batch68PointP6463

section Batch68StableP3263
set_option linter.all false

section UnitStationaryF128Bound65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryF128Bound65

section UnitStationaryF128Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stF128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨32703153,1351701,-29139949,6711650,7858924,-4773312,-2588584,0,2485638,50,0,5000000000,-5634475,20,372970,0,138088⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,ezr,t0,l0,y0,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pole.1,re,ut,t0,l0,y0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,t0,l0,y0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,t0,l0,y0,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,av,erz,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,av,erz,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,av,erz,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,av,erz,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,av,erz,t0,l0,y0,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,ez,tf,cm,ezr,erz,ar,ya,re,kwz,h.q.hr,y0,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,un,ut,uv,hmin,ez,kz,tf,cm,ezr,erz,ar,ya,re,kwz,h.q.hr,y0,d1x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,hmin,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,ie,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,lmu,wax0,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·rcases step53 w (42) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hmin,hg,hk,lmu,wax0,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,hk,lmu,wax0,wax3,d0x0,d1x0,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (35) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,lmu,wax0,wax3,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax3,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (39) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,lmu,wax0,wax3,d0x0,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax3,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,hk,lmu,wax0,wax3,d0x0,d6x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,uk,hmin,ie,g0x0,wax0,wax2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.bi,h.so,h.cz,re,un,ut,hmin,hk,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hk,g0x0,wax0,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,re,un,ut,av,cm,hmin,hk,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[hmin,g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,hmin,hk,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (1) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hr,h.q.hs,h.bi,h.cz,un,ut,uk,cm,hmin,ie,y,d0x0,d1x0,d2x0,d3x0,d5x0]
        ·linarith only[h.bi,h.so,h.cz,re,un,ut,cm,hmin,hk,y,d1x0,d1x1,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hmin,hk,y,d1x0,d1x1,d2x0,d4x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,hmin,ie,hk,y,d1x0,d1x1,d2x0,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,hmin,hk,rv,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,hmin,hg,la,high.eq,wax0,wax2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryF128Bound64

section UnitStationaryP32Bound65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stP32rangex65:Rules53 .p 32 ⟨35266273,2633261,-30632811,7771427,7545578,-3762993,-4777243,0,434234,50,0,5000000000,-3836951,20,298273,25436,427934⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,ezr,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,un,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.pay.pole.1,re,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ez,kwz,z0x1,d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,uk,z0x1,d0x0,d1x0,d2x0,d3x0]
      ·rcases step53 k (-1) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,z0x1,d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,z0x0,z0x1,d0x0,d1x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d1x0,d3x1,d3x2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x0,d1x3,d1x5,ve,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (8) with d3x0|d3x0
      ·linarith only[z0x0,d1x0,ve,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,kz,z0x1,d1x0,d1x5,d2x0,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,un,ut,cm,ef,her,hw,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·rcases step53 r (33) with d2x0|d2x0
     ·linarith only[hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d2x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ef,gr,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d1x0,d2x0]
      ·linarith only[h.q.hc,h.bi,h.so,h.cz,re,un,ut,hk,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hk,g0x0,wax0,wax1,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hk,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (12) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,un,ut,yn,ya,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
   ·rcases step53 r (22) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,un,ut,yn,ya,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,av,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·linarith only[ay,d2x1,d3x0]
       ·rcases step53 k (20) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d1x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d2x2]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d2x2,d3x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,yn,ya,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d3x0]
      ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d2x0,d2x1,d3x0]
      ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d2x1,d2x5,d3x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·linarith only[h.q.hi,h.cz,h.pay.pole.1,ut,lm,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.bi,d1x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryP32Bound65

section UnitStableP3263
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableP32_0_63:Rules53 .p 32 ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,re,ezr,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,ut,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,re,ezr,z0x0,z0x1,z0x2,z0x4,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,ut,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,z0x2,z0x4,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,z0x2,z0x4,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,erz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ez,kz,kwz,z0x0,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-3) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ez,kwz,z0x1,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,uk,ez,z0x1,d0x0,d1x0,d2x0]
     ·rcases step53 k (-1) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.pay.pole.1,ut,ez,z0x1,d0x0,d1x0,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,z0x1,d0x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d3x0,d4x0,d5x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,kz,z0x0,z0x1,d0x0,d4x0,d4x5,ve]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,z0x0,z0x1,d2x1,d2x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,cm,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,cm,hg,z0x1,z0x2,d0x0]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,un,ut,cm,ef,gr,hw,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pole.1,cm,ie,gr,her,z0x0,z0x1,z0x2,d0x0,d0x5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,un,ut,uv,cm,ef,gr,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases step53 w (1) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (-1) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d0x0,d2x0]
      ·linarith only[h.q.hc,h.bi,h.so,re,un,ut,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·have vr:=hv d1x0
      linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,d1x0,d1x5,vr]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ie,hk,g0x0,wax0,wax1,wax2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,cm,hk,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,re,un,ut,cm,ie,hk,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (12) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ie,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,un,ut,ay,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d2x0,d2x1,d2x5]
     ·rcases step53 k (20) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,un,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[ya,d1x0,d3x1]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·linarith only[h.q.hi,h.pay.pole.1,ut,lm,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.bi,d1x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,cm,ie,lm,la,high.eq,g0x1,y]
theorem stableP32_1_63:Rules53 .p 32 ⟨313513874,156757107,-245700146,59354617,63496056,-28343495,-34990237,0,3129308,50,0,150000500,-34793326,0,2985078,853988,3381850⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,kz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,kz,z0x0,z0x1,z0x2,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,un,ut,uv,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,un,ut,uv,ez,kz,kwz,z0x0,z0x2]
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.so,un,ut,z0x1,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,d0x0,d2x0,d2x3,d2x5,ve]
   ·rcases splitGap53 h.q.hp (by decide) (8) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,un,ut,ez,z0x0,z0x1,d0x0,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,un,ut,uv,z0x1,d0x0,d0x1,d1x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,uv,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases step53 r (33) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,un,ut,cm,hg,ef,z0x0,z0x1,z0x2,d0x0,d2x0]
     ·linarith only[hg,z0x0,d0x0,d1x0,d2x1,d2x3]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,ef,gr,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,un,ut,ue,hs,g0x0,wax0,wax1,wax2,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,hs,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,av,hg,la,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,un,ut,uv,ie,g0x0,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.so,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,un,ut,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,uv,ie,g0x0,wax0,wax1,wax2,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5,d2x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStableP3263
end Batch68StableP3263

section Batch68PointA6463
set_option linter.all false

section UnitPriceSiteF64y60
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPriceSiteF64y60

section UnitPriceSiteA32y60
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPriceSiteA32y60

section UnitPriceSiteE64y60
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rE64y60p1 {P:ℤ} (hp:64≤P):EvenRules53 P ⟨37235456310,29995201001,-27622395265,13415769279,9582693234,-3194230371,-13096344322,1001,3194230372,0,0,960,2120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,B,h.bi,h.so,A,un,ue,yn,h.q.hc,hg,hw,h.oddLimit,s0,s1]
   ·have s16:1≤e:=by have:=B;omega
    linarith only[lev,B,h.bi,h.so,A,un,ue,yn,h.q.hc,hg,hw,s0,s12,s13]
  ·linarith only[lev,B,h.bi,h.q.he.2,h.so,A,un,uv,ue,yn,h.q.hc,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.1
  have F:=h.q.hs
  have I:=h.so
  have J:=h.oddLimit
  have K:=h.q.hc
  have M:=h.bucket
  have N:=h.bi
  have Q:=h.q.hv.1
  have R:=h.q.hH
  have S:=h.b0
  have U:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases h.mains60 high.toHigh53 with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,h.q.ha,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,B,N,un,uv,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s2,s3]
     ·rcases splitGap53 h.q.hp (by decide) (22) with s4|s4
      ·linarith only[lev,B,N,un,ay,cm,ie,high.eq,high.w5,lm,s0,s1,s2,s31,s4]
      ·linarith only[lev,B,N,un,ay,cm,ie,high.eq,high.w2,high.w5,lm,s0,s1,s2,s31,s4]
    ·linarith only[lev,B,D,F,I,un,yn,high.w2,high.w5,lm,la,J,s0,s2,s21]
    ·linarith only[lev,B,D,F,I,un,yn,high.w2,high.w5,lm,la,s0,s1,s2,s21]
    ·linarith only[lev,B,D,F,I,un,yn,K,cm,high.w2,high.w5,lm,la,s0,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,un,yn,cm,high.w2,high.w5,lm,la,s0,s1,s2]
    ·linarith only[lev,B,D,F,I,un,yn,high.w2,high.w5,lm,la,J,s0,s2,s21]
    ·linarith only[lev,B,S,h.q.ha,I,un,yn,high.eq,high.w2,high.w5,lm,la,s0,s2,s21]
    ·linarith only[lev,B,D,F,I,un,yn,K,cm,high.w2,high.w5,lm,la,s0,s21]
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,F,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s01,s02,s1,s2]
    ·linarith only[lev,B,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s01,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,B,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s01,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,A,un,yn,cm,high.w2,high.w5,la,s01,s1,s2]
    ·linarith only[lev,B,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s01,s2,s21]
    ·linarith only[lev,B,S,I,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,B,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s01,s21]
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,F,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases U with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,B,N,D,A,un,ay,cm,high.eq,high.w2,high.w5,s01,s1,s2,s3]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,B,N,I,A,un,ay,cm,high.eq,high.w2,high.w5,s1,s2,s31,s36]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,A,un,yn,cm,high.w2,high.w5,lm,la,s1,s2]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,S,I,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,F,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases U with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 h.q.hp (by decide) (22) with s5|s5
       ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w5,lm,s1,s2,s3,s5]
       ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w2,high.w5,lm,s1,s2,s3,s5]
      ·linarith only[lev,B,N,I,A,un,ay,cm,high.w2,high.w5,la,s1,s2,s3,s4]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,B,N,I,A,un,ay,cm,high.eq,high.w2,high.w5,s1,s2,s31,s36]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,A,un,yn,cm,high.w2,high.w5,lm,la,s1,s2]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,I,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,F,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases U with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases splitGap53 h.q.hp (by decide) (22) with s4|s4
      ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w5,lm,s1,s2,s3,s4]
      ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w2,high.w5,lm,s1,s2,s3,s4]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,B,N,I,A,un,ay,cm,high.eq,high.w2,high.w5,s1,s2,s31,s36]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,A,un,yn,cm,high.w2,high.w5,lm,la,s1,s2]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,I,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
theorem rE64y60p2 {P:ℤ} (hp:64≤P):EvenRules53 P ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.bi,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,ezr,kz,t]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,rb,erz,t]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,rb,erz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hv.2
  have F:=h.q.he.2
  have I:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,D,F,re,h.so,B,A,un,yn,I,rb,hg,hw,s0,s1]
   ·have s16:1≤e:=by have:=h.q.hi;omega
    linarith only[lev,h.b0,D,re,h.so,B,A,un,yn,I,hg,hw,s0,s12,s13]
  ·rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
   ·linarith only[lev,h.q.hi,h.bi,F,h.so,B,A,un,uv,yn,I,hg,hw,s0,s1]
   ·linarith only[lev,h.bi,D,h.q.ha,F,h.so,B,A,un,uv,yn,I,h.pay.floor,hg,hw,s1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hv.2
  have F:=h.so
  have I:=h.q.hc
  have J:=h.q.he.2
  have K:=h.bi
  have M:=h.pay.floor
  have N:=h.bucket
  have Q:=h.q.hi
  have R:=h.b0
  have S:=h.vCases
  have U:=h.q.hH
  have V:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases h.mains60 high.toHigh53 with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·linarith only[lev,R,D,F,B,un,yn,ay,I,hg,high.eq,high.w2,la,s0,s01,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,Q,K,D,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s01,s1,s2,s3]
     ·rcases splitGap53 V (by decide) (22) with s4|s4
      ·rcases step53 e 0 with s5|s5
       ·linarith only[lev,K,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s5]
       ·rcases splitGap53 V (by decide) (21) with s6|s6
        ·linarith only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w5,lm,s01,s1,s2,s31,s6]
        ·linarith only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s6]
      ·linarith only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s4]
    ·linarith only[lev,K,D,J,F,B,un,ay,I,high.w2,high.w5,la,s0,s01,s2,s21]
    ·linarith only[lev,K,D,J,F,B,un,ay,high.w2,high.w5,la,s0,s01,s1,s2,s21]
    ·linarith only[lev,K,D,J,F,B,un,ay,I,cm,high.w2,high.w5,la,s0,s01,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,Q,K,D,J,F,un,ay,cm,M,high.eq,high.w2,high.w5,s01,s1,s2]
    ·linarith only[lev,K,D,J,F,B,un,ay,I,hg,high.w2,high.w5,la,s0,s01,s21]
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,K,D,J,F,B,un,ay,high.eq,high.w2,high.w5,s0,s01,s2,s21,s3]
     ·linarith only[lev,D,F,B,un,ay,ie,high.eq,high.w2,high.w5,lm,la,s0,s2,s21,s31]
    ·linarith only[lev,K,D,J,F,B,un,ay,I,cm,high.w2,high.w5,la,s0,s01,s21]
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 V (by decide) (25) with s3|s3
     ·linarith only[lev,R,D,J,F,B,A,un,yn,ay,I,hg,high.eq,la,s1,s3]
     ·rcases step53 k (39) with s4|s4
      ·linarith only[lev,R,D,F,B,A,un,yn,I,hg,ie,high.eq,high.w2,la,s1,s3,s4]
      ·rcases splitGap53 V (by decide) (26) with s5|s5
       ·rcases step53 k (40) with s6|s6
        ·linarith only[lev,R,D,F,B,A,un,yn,I,hg,ie,high.eq,la,s1,s2,s3,s6]
        ·linarith only[lev,Q,R,D,J,F,B,A,un,ay,I,hg,high.eq,la,s1,s5,s6]
       ·linarith only[lev,Q,R,D,F,B,A,un,yn,ay,I,M,hg,high.eq,la,s1,s5]
    ·linarith only[lev,R,D,J,F,B,A,un,yn,ay,I,hg,high.eq,la,s1,s2]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,Q,K,A,un,yn,cm,high.eq,high.w2,lm,s01,s02,s03,s1,s2,s3]
     ·have s36:1≤e:=by have:=Q;omega
      linarith only[lev,K,A,un,ay,cm,ie,high.eq,high.w2,s01,s02,s03,s1,s2,s3,s36]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,hg,high.eq,high.w2,la,s02,s03,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,high.eq,high.w2,la,s02,s03,s1,s2,s21]
    ·linarith only[lev,D,F,B,A,un,ay,I,cm,high.eq,high.w2,la,s02,s03,s1,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,K,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.eq,high.w2,la,s02,s03,s2,s21]
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,K,F,B,A,un,yn,ay,ie,high.eq,high.w2,la,s02,s2,s21,s3]
     ·have s36:1≤e:=by have:=Q;omega
      linarith only[lev,Q,J,F,B,A,un,ay,high.eq,high.w2,la,s02,s2,s21,s31,s33]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.eq,high.w2,la,s02,s03,s21]
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·linarith only[lev,R,D,F,B,A,un,yn,ay,I,M,hg,high.eq,la,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 i 0 with s4|s4
      ·linarith only[lev,K,A,un,yn,ay,cm,high.eq,high.w5,lm,s01,s03,s1,s2,s3,s4]
      ·linarith only[lev,K,J,A,un,yn,cm,high.w2,high.w5,lm,s01,s03,s1,s2,s3,s4]
     ·have s36:1≤e:=by have:=Q;omega
      linarith only[lev,K,D,J,A,un,ay,cm,high.eq,high.w2,high.w5,s03,s1,s2,s3,s31]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,I,M,hg,high.w2,high.w5,la,s21]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,M,high.w2,high.w5,la,s1,s2,s21]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,I,M,high.w2,high.w5,la,s1,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,Q,K,D,J,F,A,un,ay,cm,M,high.eq,high.w2,high.w5,s1,s2]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,I,M,high.w2,high.w5,la,s2,s21]
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,J,F,B,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21,s3]
     ·have s36:1≤e:=by have:=Q;omega
      linarith only[lev,Q,J,F,B,A,un,ay,high.eq,high.w2,high.w5,la,s2,s21,s31,s33]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,I,cm,M,high.w2,high.w5,la,s21]
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·linarith only[lev,R,D,F,B,A,un,yn,I,hg,high.eq,high.w2,la,s01,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,Q,K,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,high.w2,high.w5,la,s02,s03,s1,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,K,D,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,ie,high.eq,high.w2,lm,s01,s02,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·linarith only[lev,R,D,F,B,A,un,yn,I,hg,high.eq,high.w2,la,s01,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,Q,K,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,high.w2,high.w5,la,s02,s03,s1,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,K,D,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,ie,high.eq,high.w2,lm,s01,s02,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPriceSiteE64y60

section UnitPointA6463
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPointA6463
end Batch68PointA6463
