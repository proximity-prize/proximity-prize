import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section ProofsPointP6463
section UnitPriceSiteF32y60
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K1B:Rules53 .f 32 ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,A,un,D,I,ezr,erz,kz,kwz,t,l,y]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,h.q.he.1,A,un,yn,D,I,F,ezr,erz,kz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)<= -H:=by have:=h.q.hH;omega
   obtain s0x|s0x:=h.byR74 3
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,ut,uv,uk,D,I,F,ez,kz,kwz,low,y,s0x]
   ·rcases h.ucJ with ⟨s1x,s1x1⟩|⟨s1x,s1x1⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩|⟨s1x,s1x1,s1x2,s1x3⟩
    ·rcases h.fix with s2x|⟨s2x,s2x1,s2x2⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,h.so,uv,D,I,F,ez,kz,kwz,y,s0x,s1x,s2x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,h.so,uv,uk,D,I,F,ez,kwz,y,s0x,s1x,s2x1]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,h.so,ut,uv,uk,D,I,F,ez,kz,kwz,y,s0x,s2x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,ut,uv,uk,D,I,F,ez,kz,y,s0x,s1x,s2x1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,B,J,A,ut,uv,D,I,F,ez,kz,kwz,y,s0x,s1x1,s1x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,I,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,a7,y,x]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,h.q.hv.2,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,a7,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,I,J,A,un,uv,yn,cm,K,D,ie,gr,a7,t,y,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,I,J,A,un,uv,yn,cm,K,D,gr,a7,a1,l,y,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,I,h.q.hv.2,J,A,uv,yn,cm,K,D,ie,gr,a7,a1,y,B]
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,t,l,y,s0x]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·obtain s1x|s1x:=h.byR74 7
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,B,J,A,ut,uv,N,K,hg,hk,lmu,t,y,s0x,s1x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,F,J,A,uv,cm,K,ie,hk,lmu,l,y,g,s0x,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,re,J,A,ut,ue,cm,K,hk,rv,l,y,g,s0x]
    ·have s0x6:1<=e:=by have:=D;omega
     have a8:=hv s0x
     obtain s1x|s1x:=h.byR74 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,ut,uv,cm,K,hk,rv,l,y,g,a8,s1x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,F,B,J,A,uv,cm,K,hk,rv,l,y,g,s1x]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0x|s0x
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,Q,B,J,A,uv,N,cm,K,hs,rv,hL,lmu,g,y,s0x]
   ·rcases uca nuq with s1x|⟨s1x,s1x1⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,F,B,J,A,uv,cm,K,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,A,uv,ue,K,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,re,J,A,ut,ue,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1<=e:=by have:=D;omega
       have ab:=hv s3x
       obtain s4x|s4x:=h.byR74 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,ut,uv,K,hk,rv,y,s1x,s1x1,s2x,s2x1,ab,s4x]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,F,B,J,A,uv,K,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,hL,y,s0x,s1x,s2x1]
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1<=w:=high.hw
  obtain ⟨rest,aj,ai,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,J,h.q.ha,B,A,uv,K,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,J,B,M,A,uv,K,I,F,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,B,M,A,uv,ue,K,I,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,N,J,h.q.ha,B,A,uv,K,I,F,hg,high.eq,high.w2,la,y,t]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,N,B,M,A,un,uv,K,I,hg,high.eq,high.w2,la,y,t,l]
   ·obtain s0x|s0x:=h.byR74 10
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,J,h.q.ha,B,M,ut,av,K,I,F,hg,high.eq,la,y,t,s0x]
    ·obtain s1x|s1x:=step53 e 0
     ·obtain s2x|s2x:=h.byR74 11
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,N,M,A,av,K,I,F,hg,ie,high.eq,la,y,t,s1x,s2x]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,M,A,uv,K,cm,I,F,ie,high.eq,high.w2,la,y,t,s1x,s2x]
     ·rcases R with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.ubv high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,Q,M,uv,av,K,I,F,hg,high.eq,la,y,t,s0x,s2x,s3x]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,N,M,ut,av,K,I,F,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,N,M,ut,av,K,I,F,high.eq,la,y,t,s0x,s2x,s3x,s3x2]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,M,ut,av,K,I,F,high.eq,high.w2,la,y,t,s0x,s1x,s2x,s3x1]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,M,ut,av,K,I,F,high.eq,high.w2,la,y,t,s0x,s1x,s2x,s3x1]
      ·have s2x6:1<=e:=by have:=D;omega
       obtain s3x|s3x:=h.byR74 11
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,J,B,A,uv,K,I,F,hg,high.eq,la,y,t,s2x1,s2x3,s3x]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,Q,M,A,un,uv,cm,I,F,ie,high.eq,la,g,y,t,s3x]
   ·rcases h.ubv high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,Q,B,uv,av,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,J,B,uv,av,cm,I,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1]
    ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,J,ut,av,cm,I,ie,high.eq,high.w2,la,g,y,t,l,s0x2,s1x]
     ·have a9:1<=e:=by have:=D;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,Q,B,ut,cm,I,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5]
    ·rcases R with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,B,ut,av,cm,I,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·have a9:1<=e:=by have:=D;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,Q,B,ut,cm,I,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,J,ut,cm,I,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,J,ut,cm,I,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,Q,B,M,A,uv,cm,I,F,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,Q,B,M,A,uv,cm,I,F,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=aj g
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,J,B,M,A,uv,ue,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=ai g
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,J,B,M,A,uv,ue,I,F,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,B,re,M,A,uv,ue,K,I,F,high.eq,hw,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitPriceSiteF32y60
section UnitPointE3263
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K1A:EvenRules53 32 ⟨41025628,27133404,-25351288,11971899,9040154,-17053345,-12381862,681502,3752272,17435222,238121,7215172,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.ucJ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,d0x0,d1x0]
   ·obtain d2x0|d2x0:=step53 w 0
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kwz,d0x0,d2x0]
    ·obtain d3x0|d3x0:=h.byR74 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d2x0,d3x0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,d1x1,d3x0]
   ·obtain d2x0|d2x0:=ubS (ubj a) (by decide) 1
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0]
   ·obtain d2x0|d2x0:=ubS (ubj a) (by decide) 1
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,az,d1x1,d2x0]
   ·obtain d2x0|d2x0:=ubS (ubj a) (by decide) 1
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,d1x1,d2x0]
   ·obtain d2x0|d2x0:=ubS (ubj a) (by decide) 1
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d2x0]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,d0x0,d1x1,d2x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,hz.hw,d0x0]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain d0x0|d0x0:=h.byR74 10
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·rcases h.ubv high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,yn,cm,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,cm,high.eq,high.w2,d0x0,d1x0,d2x1,d2x3]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.ha,hg,lm,high.eq,high.w2,d0x0,d2x1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d0x0,d2x1]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.ubv high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·obtain d3x0|d3x0:=h.byT74 0
     ·obtain d4x0|d4x0:=h.byR74 11
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.bi,uv,ay,ie,lm,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·obtain d5x0|d5x0:=step53 k 22
       ·obtain d6x0|d6x0:=ubS (ubj a) (by decide) 1
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,av,ay,hg,high.eq,d2x0,d3x0,d7x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d4x0,d5x0,d6x0,d7x0]
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,ya,hg,high.eq,d2x0,d3x0,d6x0,d7x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d5x0,d7x0]
       ·obtain d6x0|d6x0:=h.byR74 12
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.ha,hg,high.eq,d5x0,d6x0,d7x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d4x0,d7x0]
        ·obtain d7x0|d7x0:=step53 k 23
         ·obtain d8x0|d8x0:=ubS (ubj a) (by decide) 3
          ·obtain d9x0|d9x0:=ubV hb0 (by decide) 2
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d5x0,d8x0,d9x0]
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,ay,ie,high.eq,high.w5,d1x0,d6x0,d7x0,d8x0,d9x0]
          ·obtain d9x0|d9x0:=ubV hb0 (by decide) 2
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d5x0,d9x0]
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d7x0,d9x0]
         ·obtain d8x0|d8x0:=step53 r 27
          ·obtain d9x0|d9x0:=h.byR74 13
           ·obtain d10x0|d10x0:=ubV hb0 (by decide) 2
            ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,av,hg,high.eq,d2x0,d3x0,d7x0,d8x0,d10x0]
            ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d6x0,d10x0]
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.1,d8x0,d9x0]
          ·obtain d9x0|d9x0:=step53 w 48
           ·obtain d10x0|d10x0:=ubS (ubj a) (by decide) 5
            ·obtain d11x0|d11x0:=ubV hb0 (by decide) 2
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d7x0,d10x0,d11x0]
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d8x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=ubV hb0 (by decide) 2
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d7x0,d9x0,d11x0]
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,d1x0,d2x0,d2x1,d3x0,d8x0,d9x0,d10x0,d11x0]
           ·obtain d10x0|d10x0:=step53 e 0
            ·obtain d11x0|d11x0:=step53 k 24
             ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.b0,h.so,ie,d9x0,d10x0,d11x0]
             ·obtain d12x0|d12x0:=ubS (ubj a) (by decide) 7
              ·obtain d13x0|d13x0:=step53 r 29
               ·obtain d14x0|d14x0:=h.byR74 14
                ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,ie,high.w5,d1x0,d9x0,d10x0,d14x0]
                ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.1,d13x0,d14x0]
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d11x0,d12x0,d13x0]
              ·obtain d13x0|d13x0:=ubV hb0 (by decide) 2
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,uv,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d11x0,d13x0]
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.bi,uv,ya,ie,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d12x0,d13x0]
            ·obtain d11x0|d11x0:=step53 b 0
             ·obtain d12x0|d12x0:=ubS (ubj a) (by decide) 6
              ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,uv,ay,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d7x0,d9x0,d10x0,d11x0,d12x0]
              ·obtain d13x0|d13x0:=ubV hb0 (by decide) 2
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.so,ay,high.eq,d1x0,d2x0,d2x1,d3x0,d7x0,d9x0,d10x0,d11x0,d13x0]
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,uv,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d9x0,d10x0,d11x0,d12x0,d13x0]
             ·obtain d12x0|d12x0:=step53 r 29
              ·obtain d13x0|d13x0:=ubV hb0 (by decide) 2
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[d7x0,d9x0,d12x0,d13x0]
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.2,h.bi,uv,ay,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d8x0,d10x0,d13x0]
              ·obtain d13x0|d13x0:=h.byR74 14
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,d12x0,d13x0]
               ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,ay,high.eq,high.w5,d1x0,d2x0,d2x1,d3x0,d10x0,d11x0,d13x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,un,yn,hg,high.eq,d3x0,d4x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,un,uv,ay,ie,high.eq,high.w2,high.w5,d1x0,d2x1,d3x0,d4x0]
    ·obtain d3x0|d3x0:=step53 k 21
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·obtain d5x0|d5x0:=step53 w 38
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 1
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,la,hw,high.eq,d6x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,high.eq,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 k 19
        ·obtain d7x0|d7x0:=step53 e 0
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hv.1,h.b0,h.so,ie,d5x0,d6x0,d7x0]
         ·obtain d8x0|d8x0:=h.byR74 12
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,d4x0,d5x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d5x0,d6x0,d7x0,d8x0]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·obtain d8x0|d8x0:=ubS (ubj a) (by decide) 1
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d4x0,d6x0,d7x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,d4x0,d6x0,d7x0,d8x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[high.eq,d1x0,d4x0,d5x0,d7x1,d7x3]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[high.eq,d0x0,d1x0,d2x1,d3x0,d4x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x1,d2x3,d4x0,d5x0,d6x0]
       ·obtain d6x0|d6x0:=step53 w 43
        ·obtain d7x0|d7x0:=h.byR74 11
         ·obtain d8x0|d8x0:=ubV hb0 (by decide) 2
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,ya,hg,high.eq,d3x0,d5x0,d7x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,d2x3,d4x0,d5x0,d6x0,d7x0,d8x0]
         ·obtain d8x0|d8x0:=ubV hb0 (by decide) 2
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d3x0,d4x0,d6x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x3,d4x0,d5x0,d6x0,d7x0,d8x0]
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,d1x0,d3x0,d4x0,d7x0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d1x0,d2x1,d2x2,d2x3,d4x0,d6x0,d7x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ie,high.eq,d1x0,d3x0,d4x0,d4x1,d5x0]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d2x3,d4x0,d4x1,d5x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·obtain d4x0|d4x0:=step53 a 2
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hi,ay,high.eq,d0x0,d1x0,d2x1,d2x2,d3x0,d5x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d4x0,d6x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d2x3,d3x0,d4x0,d5x0,d6x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,ay,hg,high.eq,d2x2,d5x0]
       ·obtain d6x0|d6x0:=step53 k 27
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 3
         ·obtain d8x0|d8x0:=step53 b 0
          ·obtain d9x0|d9x0:=h.byR74 11
           ·obtain d10x0|d10x0:=step53 p 49
            ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.pay.pole.1,un,ay,lm,high.eq,high.w5,d1x0,d2x3,d3x0,d5x0,d8x0,d9x0,d10x0]
            ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,lm,high.w5,d1x0,d3x0,d4x0,d5x0,d8x0,d9x0,d10x0]
           ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,d1x0,d2x1,d2x3,d3x0,d5x0,d6x0,d8x0,d9x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,h.bi,d2x1,d3x0,d8x0]
         ·obtain d8x0|d8x0:=step53 r 25
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,d2x1,d3x0,d7x0,d8x0]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.2,high.w5,d1x0,d2x1,d3x0,d5x0,d6x0,d8x0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,d1x0,d2x1,d2x3,d3x0,d6x0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hi,high.eq,high.w2,d0x0,d1x0,d2x2,d3x0,d3x1]
    ·obtain d3x0|d3x0:=ubS (ubj a) (by decide) 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.1,ay,high.eq,d0x0,d1x0,d2x1,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,hg,ie,high.eq,d2x1,d2x3,d4x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d1x0,d2x2,d2x3,d4x0]
    ·obtain d3x0|d3x0:=ubS (ubj a) (by decide) 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.1,ay,high.eq,d0x0,d1x0,d2x1,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,hg,ie,high.eq,d2x1,d2x3,d4x0]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d1x0,d2x2,d2x3,d4x0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitPointE3263
end ProofsPointP6463
section ProofsPointA6463
section UnitPriceSiteF64y60
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K1D:Rules53 .f 64 ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩:=by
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,A,un,B,I,ezr,erz,kz,kwz,t,l,y]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,h.q.he.1,A,un,uv,yn,B,I,F,ezr,erz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)<= -H:=by have:=h.q.hH;omega
   rcases h.ucJ with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,h.q.he.2,uv,B,I,F,ez,kz,kwz,low,y,s0x,s1x]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,J,h.q.he.2,uv,uk,B,I,F,ez,kz,kwz,low,y,s0x,s1x1]
   ·obtain s1x|s1x:=h.byR74 7
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,ut,uk,B,I,F,ez,kz,kwz,low,y,s0x,s1x]
    ·rcases h.neg hz with s2x|⟨s2x,s2x1⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,K,ut,uv,uk,B,I,F,ez,kz,y,s0x,s1x,s2x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,ut,uv,uk,B,I,F,ez,kz,y,s0x,s1x,s2x1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,J,K,A,uv,B,I,F,ez,kz,kwz,low,y,s0x1,s0x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,I,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,a7,y,x]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,h.q.hv.2,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,a7,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,I,J,A,un,uv,yn,cm,K,D,ie,gr,a7,t,y,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,I,J,A,un,uv,yn,cm,K,D,gr,a7,a1,l,y,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,I,h.q.hv.2,J,A,uv,yn,cm,K,D,ie,gr,a7,a1,y,B]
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,t,l,y,s0x]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,Q,B,J,A,un,uv,N,K,hg,hs,rv,lmu,t,y,s0x]
    ·obtain s1x|s1x:=h.byR74 15
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,B,J,A,un,uv,N,K,hg,hk,lmu,t,y,s0x,s1x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,F,J,A,uv,cm,K,ie,hk,rv,lmu,t,y,s0x,s1x]
   ·rcases h.vCases with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,J,A,uv,ue,cm,K,hk,rv,hL,l,y,g,s0x]
    ·have ab:1<=e:=by have:=D;omega
     have a9:=hv s0x
     linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,l,y,g,a9]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0x|s0x
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,Q,B,J,A,un,uv,N,cm,K,hs,rv,hL,g,y,s0x]
   ·rcases uca nuq with s1x|⟨s1x,s1x1⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,B,J,A,un,uv,cm,K,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,A,uv,ue,K,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.vCases with s3x|⟨s3x,s3x1,s3x2,s3x3,s3x4,s3x5⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,I,F,J,A,uv,ue,K,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s3x]
      ·have s3x6:1<=e:=by have:=D;omega
       have ai:=hv s3x
       linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,A,uv,ue,K,hk,rv,y,s1x,s1x1,s2x,s2x1,ai]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,I,B,J,A,uv,ue,cm,K,hk,rv,hL,y,s0x,s1x,s2x1]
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
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1<=w:=high.hw
  obtain ⟨rest,ak,aj,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,I,B,N,A,uv,K,D,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,I,B,N,A,uv,K,D,J,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,B,N,A,uv,ue,K,D,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,R,I,U,B,A,uv,av,K,D,J,hg,high.eq,la,y,t]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,R,B,N,A,un,uv,K,D,high.eq,hw,high.w2,la,y,t,l]
   ·rcases S with s0x|⟨s0x,s0x1,s0x2,s0x3,s0x4,s0x5⟩
    ·obtain s1x|s1x:=ubS Q (by decide) 21
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,I,B,A,ut,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x]
     ·rcases h.ubv high with ⟨s2x,s2x1⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3⟩|⟨s2x,s2x1,s2x2,s2x3,s2x4⟩|⟨s2x,s2x1,s2x2,s2x3,s2x4⟩
      ·rcases h.uCases with s3x|⟨s3x0,s3x1,s3x2,s3x3,s3x4⟩
       ·obtain s4x|s4x:=step53 e 0
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,N,av,K,D,J,hg,ie,high.eq,la,y,t,s0x,s1x,s2x,s4x]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,N,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x,s3x,s4x]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,B,N,uv,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x,s3x2]
      ·obtain s3x|s3x:=step53 i 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,N,ut,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x,s3x]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,N,ut,av,K,cm,D,J,ie,high.eq,la,y,t,s0x,s1x,s2x,s3x]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,R,N,ut,av,K,D,J,high.eq,la,y,t,s0x,s1x,s2x,s2x2]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,R,N,ut,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x1]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,R,N,ut,av,K,D,J,hg,high.eq,la,y,t,s0x,s1x,s2x1]
    ·have ab:1<=e:=by have:=F;omega
     obtain s1x|s1x:=ubS Q (by decide) 22
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,I,B,A,uv,K,D,J,hg,high.eq,la,y,t,s0x1,s0x3,s1x]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,I,N,A,uv,cm,D,J,ie,high.eq,g,y,t,s0x1,s1x]
   ·rcases h.ubv high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,B,uv,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·obtain s2x|s2x:=ubS Q (by decide) 20
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,I,B,uv,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x,s2x]
      ·obtain s3x|s3x:=step53 e 0
       ·obtain s4x|s4x:=ubS Q (by decide) 21
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,av,cm,D,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s3x,s4x]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,av,cm,D,ie,high.eq,high.w5,lm,g,y,t,l,s0x,s1x1,s4x]
       ·rcases h.uCases with s4x|⟨s4x0,s4x1,s4x2,s4x3,s4x4⟩
        ·obtain s5x|s5x:=h.byT74 0
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,B,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1,s4x,s5x]
         ·obtain s6x|s6x:=step53 a 0
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,cm,D,high.eq,lm,g,y,t,l,s1x1,s2x,s3x,s4x,s5x,s6x]
          ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,cm,D,ie,high.eq,lm,g,y,t,l,s1x1,s2x,s3x,s4x,s5x,s6x]
        ·obtain s5x|s5x:=ubS Q (by decide) 21
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,I,B,uv,cm,D,high.w5,lm,g,y,t,l,s0x,s1x1,s4x2,s5x]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,uv,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1,s3x,s4x2,s5x]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·obtain s2x|s2x:=step53 e 0
      ·obtain s3x|s3x:=ubS Q (by decide) 21
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,U,ut,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s0x1,s2x,s3x]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,ut,cm,D,high.eq,high.w2,high.w5,g,y,t,l,s0x,s0x1,s1x,s3x]
      ·obtain s3x|s3x:=ubS Q (by decide) 20
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,I,U,A,av,cm,D,high.eq,high.w2,g,y,t,l,s0x2,s1x,s3x]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,ut,av,cm,D,ie,high.eq,g,y,t,l,s0x,s0x2,s1x,s2x,s3x]
     ·have a8:1<=e:=by have:=F;omega
      obtain s2x|s2x:=ubS Q (by decide) 21
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,B,ut,av,cm,D,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x5,s2x]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,A,un,uv,cm,D,ie,high.eq,high.w2,g,y,t,l,s1x1,s2x]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·obtain s2x|s2x:=ubS Q (by decide) 20
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,I,U,B,ut,av,cm,D,high.w2,high.w5,lm,g,y,t,l,s2x]
      ·obtain s3x|s3x:=step53 e 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,ut,cm,D,high.w2,high.w5,g,y,t,l,s0x,s0x1,s1x,s3x]
       ·obtain s4x|s4x:=step53 a 0
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,ut,av,cm,D,high.eq,lm,g,y,t,l,s1x,s2x,s3x,s4x]
        ·obtain s5x|s5x:=ubS Q (by decide) 21
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,B,ut,K,D,hg,high.eq,lm,y,t,l,s0x,s0x1,s1x,s4x,s5x]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,ut,cm,D,high.w2,high.w5,g,y,t,l,s0x,s1x,s3x,s5x]
     ·have a8:1<=e:=by have:=F;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,B,ut,cm,D,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,I,ut,cm,D,ie,high.eq,high.w2,lm,g,y,t,l,s0x,s0x1,s1x]
     ·have a8:1<=e:=by have:=F;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,I,ut,cm,D,high.eq,high.w2,g,y,t,l,s0x1,s0x2,s1x,s1x1,s1x5]
    ·rcases S with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,I,ut,cm,D,ie,high.eq,high.w2,lm,g,y,t,l,s0x,s0x1,s1x]
     ·have a8:1<=e:=by have:=F;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,M,I,ut,cm,D,high.eq,high.w2,g,y,t,l,s0x1,s0x2,s1x,s1x1,s1x5]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,B,N,A,uv,cm,D,J,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,F,M,B,N,A,uv,cm,D,J,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=ak g
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,I,B,N,A,uv,ue,D,J,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=aj g
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,I,B,N,A,uv,ue,D,J,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,B,re,N,A,uv,ue,K,D,J,high.eq,hw,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitPriceSiteF64y60
section UnitPriceSiteE64y60
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K1E {P:ℤ} (hp:64<=P):EvenRules53 P ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w)<= -H at cost
  rcases cost with t|t|t
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,h.bi,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,ezr,kz,t]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,h.bi,h.q.hv.2,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,rb,erz,t]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,h.bi,h.q.hv.2,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,rb,erz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hv.2
  have F:=h.q.he.2
  have I:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain s0|s0:=step53 k 2
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,F,re,h.so,B,A,un,yn,I,rb,hg,hw,s0,s1]
   ·have s16:1<=e:=by have:=h.q.hi;omega
    linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,h.b0,D,re,h.so,B,A,un,yn,I,hg,hw,s0,s12,s13]
  ·obtain s1|s1:=h.byR74 0
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,h.q.hi,h.bi,F,h.so,B,A,un,uv,yn,I,hg,hw,s0,s1]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,h.bi,D,h.q.ha,F,h.so,B,A,un,uv,yn,I,h.pay.floor,hg,hw,s1]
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
  have lev:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1<=w:=high.hw
  rcases h.ubv high.toHigh53 with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
  ·rcases u7H U hb0 with s1|s1|s1
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,D,F,B,un,yn,ay,I,hg,high.eq,high.w2,la,s0,s01,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,K,D,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s01,s1,s2,s3]
     ·obtain s4|s4:=ubS V (by decide) 22
      ·obtain s5|s5:=step53 e 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s5]
       ·obtain s6|s6:=ubS V (by decide) 21
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w5,lm,s01,s1,s2,s31,s6]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s6]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s4]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,un,ay,I,high.w2,high.w5,la,s0,s01,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,un,ay,high.w2,high.w5,la,s0,s01,s1,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,un,ay,I,cm,high.w2,high.w5,la,s0,s01,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,K,D,J,F,un,ay,cm,M,high.eq,high.w2,high.w5,s01,s1,s2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,un,ay,I,hg,high.w2,high.w5,la,s0,s01,s21]
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,un,ay,high.eq,high.w2,high.w5,s0,s01,s2,s21,s3]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,F,B,un,ay,ie,high.eq,high.w2,high.w5,lm,la,s0,s2,s21,s31]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,un,ay,I,cm,high.w2,high.w5,la,s0,s01,s21]
  ·rcases u7H U hb0 with s1|s1|s1
   ·obtain s2|s2:=step53 i 0
    ·obtain s3|s3:=ubS V (by decide) 25
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,D,J,F,B,A,un,yn,ay,I,hg,high.eq,la,s1,s3]
     ·obtain s4|s4:=step53 k 39
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,D,F,B,A,un,yn,I,hg,ie,high.eq,high.w2,la,s1,s3,s4]
      ·obtain s5|s5:=ubS V (by decide) 26
       ·obtain s6|s6:=step53 k 40
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,D,F,B,A,un,yn,I,hg,ie,high.eq,la,s1,s2,s3,s6]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,R,D,J,F,B,A,un,ay,I,hg,high.eq,la,s1,s5,s6]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,R,D,F,B,A,un,yn,ay,I,M,hg,high.eq,la,s1,s5]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,D,J,F,B,A,un,yn,ay,I,hg,high.eq,la,s1,s2]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,K,A,un,yn,cm,high.eq,high.w2,lm,s01,s02,s03,s1,s2,s3]
     ·have a7:1<=e:=by have:=Q;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,A,un,ay,cm,ie,high.eq,high.w2,s01,s02,s03,s1,s2,s3,a7]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,hg,high.eq,high.w2,la,s02,s03,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,high.eq,high.w2,la,s02,s03,s1,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,D,F,B,A,un,ay,I,cm,high.eq,high.w2,la,s02,s03,s1,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,high.eq,high.w2,la,s02,s03,s2,s21]
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,F,B,A,un,yn,ay,ie,high.eq,high.w2,la,s02,s2,s21,s3]
     ·have a7:1<=e:=by have:=Q;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,J,F,B,A,un,ay,high.eq,high.w2,la,s02,s2,s21,s31,s33]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,cm,high.eq,high.w2,la,s02,s03,s21]
  ·rcases u7H U hb0 with s1|s1|s1
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,D,F,B,A,un,yn,ay,I,M,hg,high.eq,la,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·obtain s4|s4:=step53 i 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,A,un,yn,ay,cm,high.eq,high.w5,lm,s01,s03,s1,s2,s3,s4]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,J,A,un,yn,cm,high.w2,high.w5,lm,s01,s03,s1,s2,s3,s4]
     ·have a7:1<=e:=by have:=Q;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,A,un,ay,cm,high.eq,high.w2,high.w5,s03,s1,s2,s3,s31]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,A,un,ay,I,M,hg,high.w2,high.w5,la,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,A,un,ay,M,high.w2,high.w5,la,s1,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,A,un,ay,I,M,high.w2,high.w5,la,s1,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,K,D,J,F,A,un,ay,cm,M,high.eq,high.w2,high.w5,s1,s2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,A,un,ay,I,M,high.w2,high.w5,la,s2,s21]
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,J,F,B,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21,s3]
     ·have a7:1<=e:=by have:=Q;omega
      linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,J,F,B,A,un,ay,high.eq,high.w2,high.w5,la,s2,s21,s31,s33]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,J,F,B,A,un,ay,I,cm,M,high.w2,high.w5,la,s21]
  ·rcases u7H U hb0 with s1|s1|s1
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,D,F,B,A,un,yn,I,hg,high.eq,high.w2,la,s01,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,K,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,high.w2,high.w5,la,s02,s03,s1,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s03,s1,s2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,ie,high.eq,high.w2,lm,s01,s02,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
  ·rcases u7H U hb0 with s1|s1|s1
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,R,D,F,B,A,un,yn,I,hg,high.eq,high.w2,la,s01,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,Q,K,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,high.w2,high.w5,la,s02,s03,s1,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s03,s1,s2]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,ie,high.eq,high.w2,lm,s01,s02,s2,s21]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitPriceSiteE64y60
end ProofsPointA6463
